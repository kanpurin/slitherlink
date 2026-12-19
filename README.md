# スリザーリンク

「ほしのパズル」と同じシリーズのブラウザゲーム。静的な ES modules を使い、サーバーへの盤面送信はありません。

## 実行

HTTP サーバーでこのディレクトリを配信し、index.html を開きます。solver.html では任意の長方形盤面（数字 0〜3、空白 .）を入力できます。

```sh
node audit.mjs
```

## 生成・推論

セル集合の境界から単一の輪を構成し、数字をランダムな順で取り除きながら完全探索で唯一解を確認します。数字の本数と頂点次数の局所制約、輪の早期閉鎖・連結不能の判定で探索を枝刈りします。枝刈り後に未確定辺を線と×に分岐し、最大2解まで探索します。

難易度は推論ログで用いた最高レベル（1: 数字・頂点、2: 隣接制約の組合せ・単一ループ、3: 局所推論の連鎖矛盾、4: 完全探索による背理法）を表示します。推論の種類・回数と難しい推論への移行回数を重み付けしたスコアを難易度表示のツールチップで確認できます。盤面と輪の8つの対称形を比較し、最近128件について近い輪や同じ数字配置を避けます。生成と入力盤面の探索は Web Worker で行います。

参考資料: [ほしのパズル](https://github.com/kanpurin/star-puzzle)、[Jonathan Olson の解法解説](https://jonathanolson.net/slitherlink/)、[Conceptis の解法](https://www.conceptispuzzles.com/index.aspx?uri=puzzle/slitherlink/techniques)。

## Lean 証明の範囲

Slitherlink.lean は、長さ n の全 Bool リストを列挙して任意の決定可能な判定関数で絞る参照探索について、解の所属と長さ・判定関数成立との同値を証明します。forced_sound は全解の一致による推論の健全性を示します。さらに具体的な辺・頂点・数字・連結性の判定関数 boardValid を定義し、solveBoard の健全性と完全性、単一解の一意性、局所制約への緩和に基づく推論の健全性を証明します。

ブラウザ実装 engine.mjs は高速化した独立の JavaScript 実装です。盤面のグラフ変換、枝刈り、個別論理解法と参照探索の形式的な対応、Lean からの実行コード生成は未完了です。現時点でアプリの完全探索が Lean によって検証済みであるという保証はありません。

```sh
lean Slitherlink.lean
```

UI の基礎 CSS は [star-puzzle](https://github.com/kanpurin/star-puzzle) を再利用しました。Apache-2.0。



