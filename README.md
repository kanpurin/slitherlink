# スリザーリンク

「ほしのパズル」と同じシリーズのブラウザゲーム。盤面をサーバーへ送信せず、ブラウザで生成・探索・推論します。配信用は Safari 14 / iOS 14 以降に対応するよう、アプリと通常の Web Worker をそれぞれ単体の JavaScript バンドルにしています。

- ゲーム: https://kanpurin.github.io/slitherlink/
- 任意盤面ソルバー: https://kanpurin.github.io/slitherlink/solver.html

iPhone・Android のホーム画面に追加すると、専用のアイコンからゲームを起動できます。アイコンは `npm run icons` で再生成できます。

## 実行・検証

HTTP サーバーでこのディレクトリを配信し、index.html を開きます。solver.html では長方形盤面（数字 0〜3、空白 .）を入力できます。Lean生成コードを含むビルド済みの app.bundle.js と worker.bundle.js を同梱しているため、ブラウザでは Lean や Node.js をインストールする必要はありません。配信ファイルには内容に応じたバージョンを指定し、Web Worker を起動できない環境では互換モードで計算します。

```sh
npm ci
npm run audit
```

監査では、各サイズの問題生成・唯一解・推論ログ・自動補助、名前付き解法・角の線数の連鎖・数字と内外の色分けの出題、2×2盤面の直接全列挙との照合、改ざんした証明書の拒否を検査します。
WebKit の iPhone 13 相当のモバイル表示で、起動、タッチ入力、自動補助、Undo、ヒント、Worker 起動不可時の互換モード、スクリプト読み込み失敗時の案内をテストできます。

```sh
npx playwright install webkit
npm run audit:mobile
```

## 手動の内外色分け

入力モードの「外側」を選ぶとマスを青、「内側」を選ぶと橙に塗れます。同じ色をもう一度タップするか、色分けモード中に右クリックすると色を消せます。ドラッグでまとめて塗ることもできます。色は手動でも管理でき、ヒントの色表示は一時的に重ねて表示します。Undo は色と辺を操作ごとに戻し、リセット・新しい問題では色も消去します。
「色分けから線・×を自動確定」をオンにすると、両側が同じ色の辺は×、反対色の辺は線に確定します。「線・×から内外の色を自動確定」をオンにすると、片側の色が分かっている確定辺から反対側の色が決まります。盤面の外は常に外側として扱い、両方をオンにすると互いの結果を使って繰り返し確定します。これらは独立してオン・オフでき、オフにしてもその時点で記入済みの辺・色は残ります。既に確定した辺や色は上書きしません。矛盾がある場合は新たな自動確定を中断して表示します。

Lean の colorXor はこの局所関係を両方向で実行します。color_to_edge、color_from_edge_left、color_from_edge_right が、隣接マスの内外関係に一致する解を前提とした各方向の健全性を示します。手動の色はユーザーが選んだ状態として扱われます。
## 問題生成と難易度

セル集合の境界から単一の輪を構成し、数字をランダムな順で取り除きます。数字を削除するたびに直接的な論理解法だけで解答まで進めるかを試します。最終盤面は Lean 生成コードで独立に唯一解と意図した輪が一致すること、および全ての論理ステップが検査を通ることを確認してから出題します。

難易度は推論ログで用いた最高レベル（1: 数字・頂点、2: 定石・単一ループ・2条件の局所配置、3: 斜め3・2・3・角の線数の連鎖・内外の色分け・3条件の局所配置）を表示します。推論の種類・回数と難しい推論への移行回数を重み付けしたスコアをツールチップで確認できます。盤面と輪の8つの対称形を比較し、最近128件について近い輪や同じ数字配置を避けます。

生成と入力盤面の探索は Web Worker で行います。

## 形式証明

Lean 4.35.0 の標準ライブラリを用います。以下のファイルはいずれも Lean で検証されます。

| ファイル | 内容 |
| --- | --- |
| Slitherlink.lean | 参照全列挙、グラフ上の盤面妥当性、接続性の探索 |
| Verified.lean | CNFによる枝刈り付き完全探索、局所候補の検査、単位伝播、連結性の証明、探索証明書検査 |
| GraphProof.lean | 盤面判定との対応、接続性のカットによる特徴付け、各ソルバー・推論の保証 |
| Patterns.lean | 隣接・斜めの3、0と3、斜めの1と3・1同士、斜め3・2・3、盤面の角、1〜3への進入の定石 |

### 完全探索とブラウザでの高速化

完全探索の Lean 実装は各頂点・数字の制約を満たさない局所配置を CNF の禁止節として構成します。単位節を優先して辺を分岐し、割当てに従って CNF を簡約します。簡約で有効な解を失わないことを reduce_sat で、探索結果の健全性と完全性を find_sound・find_complete で証明しています。solveTwo_none_iff、solveTwo_single_iff、solveTwo_multiple_sound は解なし・唯一解・複数解の判定を保証します。

ブラウザでは生成速度を維持するため、JavaScript が探索の解候補と探索証明書を提案し、Lean から生成した certificateFlat が検査します。証明書には局所矛盾、確定辺、全分岐、完全割当て、接続性のカット、閉じた成分の外側の除外が記録されます。

verifyProof_sound は、検査が成功した証明書について、盤面の全ての有効な解が提示された解集合に含まれることを保証します。certificate_sound と flat_certificate_classifies は、次を保証します。

- 0解を受理した場合、条件に合う解が存在しません。
- 1解を受理した場合、その解が有効で、他の解は存在しません。
- 2解を受理した場合、互いに異なる有効な2解が存在します。

探索証明書を受理できなかった場合は、Lean 生成の完全探索 solveFlat に切り替えます。存在確認だけを行う場合には、answerFlat が解候補を検査します。高速な提案器の探索結果は、これらの検査を通過してからゲームやソルバーに返されます。

### 論理解法

| 解法 | 実際に呼ぶ Lean 生成関数 | 証明 |
| --- | --- | --- |
| 数字の周囲・頂点の次数 | localPatternFlat | localPattern_board_sound |
| 隣接する0と3 | localFlat | adjacent03_sound・flat_local_board |
| 斜めの0と3 | localFlat | diagonal03_sound・flat_local_board |
| 隣接する3 | localFlat / refuteFlat | adjacent33_sound・flat_refutation_board |
| 斜めの3 | localFlat | diagonal33_sound・flat_local_board |
| 斜めの3・2・3 | localFlat | diagonal323_sound・flat_local_board |
| 斜めの1同士・1と3 | localFlat | diagonal11_sound・diagonal13_sound・flat_local_board |
| 盤面の角の1・2・3 | localFlat | corner1_sound・corner2_sound・corner3_sound |
| 1・3の角の折り返し、1・2・3への進入 | localFlat | corner1_sound・corner3_sound・entering1_sound・entering2_sound・entering3_sound・flat_local_board |
| 内外の色分け | parityFlat | parity_board_sound |
| 角の2辺の線数・斜めの2の連鎖（セクター） | sectorFlat | sector_board_sound・checkFacts_sound |
| 数字と内外の色分け | colorCountFlat | colorCount_board_sound・pairParityCheck_sound |
| 単一ループ制約 | cutFlat / refuteFlat | cut_board_sound・flat_refutation_board |
| 2〜3条件の局所配置 | localFlat | flat_local_board |

名前付きの定石は対象の数字と角を示し、必要な線の本数や頂点の次数から根拠を日本語で説明します。隣接する3の共通辺は、共通辺を×にして2マスを囲む輪を作ると別の線や数字の条件が満たせない場合に限り確定します。定石の標準配置は Patterns.lean で証明し、回転・反転・盤面状態を考慮した個別の候補も localFlat または上記の証明書検査を通過させます。

内外の色分けでは既に確定した線と×を通る経路を使い、線を越えるたびに色が反転します。外側とつながったマスは青が外側・橙が内側を表し、外側との関係が未確定な成分では相対的な2色として表示します。確定済みの経路と対象辺が作る閉じた経路に対応する頂点集合を構成します。parityFlat はその頂点集合の境界を対称差で重ね、対象辺以外の境界辺の状態が確定していることを確認します。各頂点の線の本数が偶数なので境界全体の線数も偶数であり、残りの1辺が確定することを parity_board_sound で証明しています。色分けヒントは対象の2マス、確定済みの経路、越えた線の回数を示します。

セクターは隣り合う2辺をひと組にしたものです。各組に入り得る線を0・1・2本の集合で表し、向かい合う組の合計本数（数字の本数、または頂点の0本・2本）から可能性を狭めます。例えば斜めに連なる2では、一方の角の本数が1本なら反対角も1本です。0〜1本・1〜2本という範囲も向かい側へ順に伝えられます。斜めの3・2・2・……・3のような定石も個別の仮定を置かずに扱えます。ヒントでは紫の角の表示と、各ステップの線数の根拠を示します。sectorFlat は各中間の本数制約を、実際の数字・頂点と既に証明された本数制約から導けることを検査します。

数字と内外の色分けでは、例えば1に接する2マスが同じ色なら、その2辺が両方線であることはできないので、2辺とも×になります。3に接する2マスが反対色なら2辺のうち1本を使うので、残り2辺は線です。色の関係は頂点の境界の偶奇で証明し、colorCountFlat でその関係と数字の本数を組み合わせた確定辺を検査します。
定石で進まないときだけ、互いに接する2〜3個の数字・頂点に含まれる最大10本の未確定辺について局所配置を検査します。ヒントでは辺に A、B などの文字を振り、各数字・頂点に必要な線の本数、可能な配置（最大12通り）、全配置で一致する辺を表示します。単一ループ制約では、現在の線が属する領域から分離された辺と、途中で輪を閉じてしまう辺を直接除外します。
仮定から連鎖的に推論を展開する連鎖矛盾や、完全探索による背理法はヒント・推論ログ・出題条件に使用しません。自由入力の盤面で直接的な解法が尽きた場合は、確定できる一手が見つからない旨を表示します。独立したソルバーページの完全探索と唯一解判定は引き続き利用できます。
自動補助も数字・頂点の検査関数を共有します。候補を発見する JavaScript と文章・強調表示は、計算結果を Lean 証明付き検査で確認する設計です。

### 保証の前提と範囲

盤面は 0 以上 edgeCount 未満の辺番号、各頂点の接続辺リスト、各数字の周囲の辺リストで表します。ブラウザは長方形格子をこの形式に変換します。接続性の証明 connected_iff_graphConnected の前提は、各頂点が範囲内の辺だけを参照することです。単一ループ条件は、選択辺が非空で、各頂点の次数が0または2かつ選択辺グラフが連結であることとして定義しています。

各ヒントは現在の線・×に合致する全ての有効な解について健全です。唯一解を仮定する必要はありません。数字・頂点の個別推論と隣接制約の組合せでは、検査対象の制約が盤面の制約に含まれることが前提です。parseMarks_spec は入力の 0（未確定）、1（×）、2（線）と内部の固定値の対応を示しています。

Lean の定理には Lean の標準公理 propext、Classical.choice、Quot.sound だけを使用しています。証明の仮定に sorryAx は含まれていません。JavaScript の盤面変換・表示、leanfran コンパイラ・ランタイム、ブラウザの動作は信頼境界です。完全探索の最悪計算量は指数的です。

## Lean コードの再生成

Lean 4.35.0、Node.js 24、leanfran 0.17.0 を使用します。

```sh
npm ci
npm run regenerate
npm run audit
```

regenerate は Lean の全証明を警告もエラーとして検証し、定理の公理一覧を出力します。次に leanfran で generated/Verified.ts を生成し、esbuild で verified.mjs にバンドルします。ブラウザ配信用に app.bundle.js と worker.bundle.js へ依存コードを含め、HTMLから参照するバージョンを更新します。CI は再生成したファイルがリポジトリのファイルと一致すること、iPhone相当のWebKitで利用できることも確認します。

Windows では leanfran 0.17.0 のソースから leanfran CLI をビルドし、LEANFRAN_CLI に実行ファイルのパスを設定してください。Linux では npm パッケージが対応バイナリを取得します。

## 参考

- [ほしのパズル](https://github.com/kanpurin/star-puzzle)
- [Jonathan Olson のスリザーリンク解法（セクター・色分け・パリティ）](https://jonathanolson.net/slitherlink/)
- [Braingle の定石（斜めの1など）](https://www.braingle.com/puzzlepedia/2-636/slitherlink.html)
- [Conceptis の解法（隣接・斜めの数字・角での進入）](https://www.conceptispuzzles.com/index.aspx?uri=puzzle/slitherlink/techniques)
- [Sugurupuzzles の解法](https://www.sugurupuzzles.com/slitherlink-solving-techniques.html)

UI の基礎 CSS は star-puzzle から再利用しています。Apache-2.0。
