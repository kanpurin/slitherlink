import { build } from 'esbuild';
import { createHash } from 'node:crypto';
import { readFileSync, writeFileSync } from 'node:fs';

// Each entry includes all of its dependencies. Classic workers avoid the
// module-worker requirement in older iPhone Safari.
const options = {
  bundle: true, format: 'iife', platform: 'browser',
  target: ['es2020', 'safari14', 'ios14', 'chrome80', 'firefox78'],
  minify: true, charset: 'utf8', legalComments: 'inline', write: false,
};
const hash = bytes => createHash('sha256').update(bytes).digest('hex').slice(0, 16);
async function emit(entry, outfile, define = {}) {
  const buildResult = await build({ ...options, entryPoints: [entry], outfile, define });
  const bytes = buildResult.outputFiles[0].contents;
  writeFileSync(outfile, bytes);
  return './' + outfile + '?v=' + hash(bytes);
}

const workerUrl = await emit('worker.mjs', 'worker.bundle.js');
const appUrl = await emit('app.mjs', 'app.bundle.js', {
  __SLITHERLINK_WORKER_URL__: JSON.stringify(workerUrl),
});

for (const name of ['index.html', 'solver.html']) {
  const html = readFileSync(name, 'utf8');
  const updated = html.replace(/(<script id="app-script" defer src=")[^"]+("><\/script>)/, '$1' + appUrl + '$2');
  if (!updated.includes(appUrl)) throw new Error('Cannot update entry script in ' + name);
  writeFileSync(name, updated);
}
console.log('Browser bundle:', appUrl, 'Worker:', workerUrl);
