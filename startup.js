(function () {
  var message = document.getElementById('startup-status');
  var retry = document.getElementById('startup-retry');
  if (retry) retry.onclick = function () { location.reload(); };

  function report() {
    var startup = document.getElementById('startup-status');
    if (startup) {
      startup.textContent = 'アプリを読み込めませんでした。再読み込みしてください。古いiOSの場合はOSを更新してください。';
    } else {
      var status = document.getElementById('status');
      if (status) status.textContent = 'アプリでエラーが発生しました。ページを再読み込みしてください。';
    }
  }

  if (typeof BigInt !== 'function' && message) {
    message.textContent = 'このブラウザは必要な機能に対応していません。iOS 14以降のSafariをご使用ください。';
  }
  window.addEventListener('error', function (event) {
    if (event.message || (event.target && event.target.id === 'app-script')) report();
  }, true);
  window.addEventListener('unhandledrejection', report);
  window.setTimeout(function () {
    if (document.getElementById('startup-status')) report();
  }, 15000);
})();
