import assert from 'node:assert/strict';
import { createServer } from 'node:http';
import { readFile } from 'node:fs/promises';
import { resolve, sep, extname } from 'node:path';
import { webkit, devices } from 'playwright';

const root = resolve('.');
const types = { '.html': 'text/html', '.css': 'text/css', '.js': 'text/javascript', '.mjs': 'text/javascript', '.png': 'image/png', '.webmanifest': 'application/manifest+json' };
const server = createServer(async (req, res) => {
  const url = new URL(req.url, 'http://localhost');
  const path = resolve(root, '.' + (url.pathname === '/' ? '/index.html' : url.pathname));
  if (path !== root && !path.startsWith(root + sep)) {
    res.writeHead(403).end();
    return;
  }
  try {
    const bytes = await readFile(path);
    res.writeHead(200, { 'Content-Type': (types[extname(path)] || 'text/plain') + '; charset=utf-8' });
    res.end(bytes);
  } catch {
    res.writeHead(404).end('Not found');
  }
});
await new Promise((res, rej) => {
  server.once('error', rej);
  server.listen(0, '127.0.0.1', res);
});
const url = process.env.SLITHERLINK_TEST_URL || 'http://127.0.0.1:' + server.address().port + '/';
let browser;
try {
  browser = await webkit.launch();
  const context = await browser.newContext(devices['iPhone 13']);
  const page = await context.newPage();
  const errors = [], workerUrls = [];
  page.on('worker', worker => workerUrls.push(worker.url()));
  page.on('pageerror', error => errors.push(error.message));
  await page.goto(url);
  const manifestUrl = new URL(await page.locator('link[rel="manifest"]').getAttribute('href'), page.url());
  const manifestResponse = await page.request.get(manifestUrl.href);
  assert(manifestResponse.ok());
  const manifest = await manifestResponse.json();
  assert.equal(new URL(manifest.start_url, manifestUrl).pathname, new URL('./', url).pathname);
  const appleIcon = await page.locator('link[rel="apple-touch-icon"]').getAttribute('href');
  const favicon = await page.locator('link[rel="icon"]').getAttribute('href');
  for (const icon of [...manifest.icons, { src: appleIcon, sizes: '180x180' }, { src: favicon, sizes: '32x32' }]) {
    const response = await page.request.get(new URL(icon.src, manifestUrl).href);
    assert(response.ok());
    assert.match(response.headers()['content-type'], /image\/png/);
    const bytes = await response.body();
    const [width, height] = icon.sizes.split('x').map(Number);
    assert.equal(bytes.readUInt32BE(16), width);
    assert.equal(bytes.readUInt32BE(20), height);
  }
  console.log('Mobile home-screen icon assets passed.');
  await page.locator('#board svg').waitFor({ timeout: 30000 });
  assert(await page.locator('#new').isEnabled());
  assert(await page.locator('button').evaluateAll(buttons => buttons.every(button => getComputedStyle(button).touchAction === 'manipulation')));
  assert.equal(await page.locator('#board').evaluate(board => getComputedStyle(board).touchAction), 'none');
  const initialScale = await page.evaluate(() => visualViewport.scale);
  await page.locator('#crossMode').tap();
  await page.locator('#crossMode').tap();
  assert.equal(await page.evaluate(() => visualViewport.scale), initialScale);
  assert(await page.evaluate(()=>document.documentElement.scrollWidth<=window.innerWidth+1));
  assert(workerUrls.some(url=>url.includes('worker.bundle.js')));
  assert(workerUrls.every(url=>!url.includes('worker.mjs')));  await page.locator('#insideMode').tap();
  await page.locator('[data-face="0"] rect').tap();
  assert.equal(await page.locator('.face-manual.color-1').count(), 1);
  await page.locator('#autoEdgesFromColors').check();
  assert((await page.locator('.mark').count()) >= 2);
  await page.locator('#undo').tap();
  assert.equal(await page.locator('.mark').count(), 0);
  await page.locator('#hint').tap();
  assert(await page.locator('#hintPanel').isVisible());
  await page.locator('#hint').tap();
  assert(!(await page.locator('#hintPanel').isVisible()));
  assert.deepEqual(errors, []);
  console.log('Mobile WebKit startup, touch input, auto marks, hint and Undo passed.');
  await page.goto(new URL('solver.html',url).href);
  await page.locator('#input').fill('..');
  await page.getByRole('button',{name:'解く',exact:true}).tap();
  await page.getByText('複数解',{exact:true}).waitFor({timeout:30000});
  assert(await page.locator('#board svg').isVisible());
  assert.deepEqual(errors,[]);
  console.log('Mobile WebKit solver passed.');
  await context.close();

  // Emulate an environment that does not support workers at all.
  const fallbackContext = await browser.newContext(devices['iPhone 13']);
  await fallbackContext.addInitScript(() => {
    window.Worker = function () { throw new Error('Worker unavailable in regression test'); };
  });
  const fallbackPage = await fallbackContext.newPage();
  await fallbackPage.goto(url);
  await fallbackPage.locator('#board svg').waitFor({ timeout: 30000 });
  await fallbackPage.locator('#new').tap();
  await fallbackPage.locator('#new:not([disabled])').waitFor({ timeout: 30000 });
  assert(await fallbackPage.locator('#board svg').isVisible());
  console.log('Worker-unavailable compatibility fallback passed.');
  await fallbackContext.close();

  // Startup remains readable when an asset cannot be loaded.
  const failureContext = await browser.newContext(devices['iPhone 13']);
  await failureContext.route('**/app.bundle.js?*', route => route.abort());
  const failedPage = await failureContext.newPage();
  await failedPage.goto(url);
  await failedPage.getByText('アプリを読み込めませんでした。再読み込みしてください。古いiOSの場合はOSを更新してください。').waitFor({ timeout: 15000 });
  assert(await failedPage.locator('#startup-retry').isVisible());
  console.log('Failed-script startup message passed.');
  await failureContext.close();
} finally {
  if (browser) await browser.close();
  await new Promise(res => server.close(res));
}
