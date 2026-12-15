# 13路盤の完璧な盤面の最小黒石数は56

[問題文](reference/q.txt)の条件を満たす**56石の盤面が存在し、55石以下では不可能**であることを Lean 4 で証明しました。問題文の「C のすべての空点」は「連結成分 C のすべての呼吸点」と解釈します。初期盤面に白石はありません。

[最終定理](Go13.lean)　[定義](Board.lean)　[盤面](q_56.txt)　[検査](Audit.lean)　[元の数学的議論](reference/Proof.md)

~~~lean
theorem minimum : Minimum 56 := minimum_of_geometry geometry
~~~

`Go13.Minimum 56` は次の二つを同時に主張します。`geometry` は [InteriorPaid.lean](InteriorPaid.lean) の `interior_paid` から導いた定理です。利用者が追加の幾何学的仮定を与える必要はありません。

- `Go13.upper` は次の盤面が完璧であり、黒石が56個であることを証明します。B は黒石、ドットは空点です。
- `Go13.lower` は任意の完璧な盤面の黒石数が56以上であることを証明します。

~~~text
...........B.
.BBB..B..BB.B
...B..B..B.B.
...BBBB..BB..
...B..B...B..
.BBB..BBBBBB.
...B..B......
...B..B......
.BBB..BBBBBB.
...B..B..B...
...B..B..B...
.BBB..B..BBB.
.............
~~~

## 再検証

Linux または WSL の Ubuntu で Git と elan を用意し、リポジトリのルートで次を実行します。

~~~bash
bash build.sh
lake env lean Audit.lean
~~~

Lean は `lean-toolchain` の 4.34.0-rc2、Mathlib は `lake-manifest.json` に記録した版を使います。初回の依存ライブラリ取得にはネット接続が必要です。ビルドは入力23ファイルと FourColor のソース20ファイルのハッシュを照合します。全9件の CNF と LRAT 証明を同梱しているため、SAT ソルバーを再実行する必要はありません。

[Audit.lean](Audit.lean) は最終定理の型を展開して照合し、依存する公理を検査します。小さい黒群とカウンターの検査について、正しい入力の受理と改変した入力の拒否も確認します。有限計算の検証に `native_decide` を使うため、通常の `propext`、`Classical.choice`、`Quot.sound` に加えて Lean のネイティブコンパイラと実行系を信頼します。`#print axioms Go13.minimum` で依存先を確認できます。

## 下限の証明の流れ

55石以下の完璧な盤面を仮定し、回転と反転の8通りのうち費用が最大となる向きを選びます。[Go13.lean](Go13.lean) の `semantic_reduction` は、この盤面から両立する外周パターンの列を取り出し、その個数が費用より4以上多いことを示します。パターン数は4から12の範囲です。`sat_limit` は、選択ビット列が辞書順最大となる向きで個数が費用より高々3しか多くなれないことを示します。向きを変えても初めの最大費用を超えないので矛盾します。

### 幾何学的な数え上げ

1. [Shared.lean](Shared.lean)、[Straight.lean](Straight.lean)、[SharedCounts.lean](SharedCounts.lean) は、共有眼の形と所有する黒群の組を調べます。[RimBound.lean](RimBound.lean) は外周の区間と空点領域を対応させ、損失を評価します。
2. [Marks.lean](Marks.lean) で追加の負担が残る黒群が単独の石であることを示します。[MarkSplit.lean](MarkSplit.lean)、[EdgePay.lean](EdgePay.lean)、[Routing.lean](Routing.lean) でこれらを分類し、外周パターンや各地点への割り当てを構成します。[RimPayment.lean](RimPayment.lean) が盤端の分を扱います。
3. [Sweep.lean](Sweep.lean) では空点を順に加え、異なる成分の合流が起きるたびに、別々の成分の起点が一つずつ失われることを示します。[WireMerge.lean](WireMerge.lean) と [SweepSum.lean](SweepSum.lean) は斜めの4方向からの走査を合算します。[TaxSum.lean](TaxSum.lean) で外周分を調整し、[Demand.lean](Demand.lean) と [Interior.lean](Interior.lean) で各地点の必要量を比較します。
4. [Frames.lean](Frames.lean) で盤端の向きと位置を88通りに整理します。[EdgeEye.lean](EdgeEye.lean) と [EdgePattern.lean](EdgePattern.lean) により、この場合も外周パターンなどで既に数えられているか、2方向で合流することを示します。[InteriorPaid.lean](InteriorPaid.lean) で内部の不等式が成立し、配分の証明が完結します。

### SATから得た上限

[Go13.lean](Go13.lean) の `sat_limit` は、幾何学的な配分を仮定せずに証明しています。55石以下の完璧な盤面に両立する外周パターンの列 xs があるとします。選択ビット列が辞書順最大になる回転・反転 r を選び、その向きの盤面の費用を E とすると、次の関係があります。

~~~text
xs.length ≤ E + 3
E = 2 × 外周の損失数 + 4 × 隅の黒石数 + 4 × 全黒の2×2の数 + starCost
~~~

[CompleteSAT.lean](CompleteSAT.lean) の `encode_aux` が、向きを選んだ後の費用が候補数より4以上小さい場合に、残りの全条項を満たす補助変数を構成します。既存の `restore` と9通りのLRAT検査から矛盾が出ます。前版の Encoding という仮定は不要になりました。

- [Counter.lean](Counter.lean) と [Networks.lean](Networks.lean) では、補助変数を「指定区間の真の入力数が閾値以上」と解釈します。黒石用の木のヒントは tree-nodes.txt と tree-steps.txt にあり、make_tree.py で再生成できます。Leanが各推論の区間、閾値、二つの区間の非重複を確認します。
- [Prices.lean](Prices.lean)、[PriceTerms.lean](PriceTerms.lean)、[PriceProof.lean](PriceProof.lean)、[Star.lean](Star.lean) では、2,155個のゲートによる費用の入力834項を展開し、角、斜めの配置、全黒の正方形の式と照合します。外周の損失を加えた入力は930項です。
- [Weights.lean](Weights.lean) と [Fill.lean](Fill.lean) は向きの変更による個数の保存と、各変数の読み出しを扱います。最終証明では、先に費用が最大の向きを選んで幾何学的な配分を適用します。その後どの向きが選ばれても費用は増えません。費用そのものが向きによらないという仮定は不要です。

### 黒群ごとの形の条件

[Shapes.lean](Shapes.lean) の `actual_shape` は、任意の盤面の各黒群について Group.Shape を証明します。単点眼との接触辺数を u、異なる接触先の数を v、黒3点と単点眼1点の正方形の担当数を l、対角の単点眼2点を含む正方形で担当する黒頂点数を d とします。

- [Seats.lean](Seats.lean) で各辺に接する正方形が高々2個であることを使い、l + d ≤ u を証明します。
- [Angles.lean](Angles.lean) で各点の上下左右の部分集合を調べ、v ≤ u ≤ 4v と 3l + 4v ≤ 4u を証明します。
- [Double.lean](Double.lean) で、v ≤ 1 なら d = 0、v ≤ 2 かつ u ≤ 3 なら d ≤ 1 を証明します。
- [BoardStats.lean](BoardStats.lean) の `allowance` が上記の個数から各群の外周用の加算分を決めます。配分案にこの関数を与えたり、群の形を仮定したりする必要がなくなりました。

### 任意の盤面から計数式を証明

[BoardStats.lean](BoardStats.lean) の中心となる定理です。

~~~lean
theorem board_counts (b : Colour) [DecidablePred b] (d : Distribution b) :
    (statistics b d).Counts (Count b)
~~~

任意の盤面 b と配分案 d に対して、以前の [Accounting.lean](Accounting.lean) にある LocalCounts を構成し、下界の計算に必要な Counts を導きます。この定理の証明は盤面の完璧性にも配分案の正しさにも依存しません。配分案 d が満たすべき不等式を [EyeBudget.lean](EyeBudget.lean) の Charges にまとめ、routing_correct で導きます。

- [VacantGraph.lean](VacantGraph.lean) で空点同士の隣接を Mathlib の SimpleGraph に移し、格子の有向辺との全単射と次数和の定理を使います。黒石の位置は孤立頂点なので次数の合計に入りません。
- [Branches.lean](Branches.lean) と [BranchCount.lean](BranchCount.lean) では、空点 x を除いても行き来できる隣接点を一組にします。4点が一組になる条件は、x が内部にあり、黒に隣接せず、非関節点であることと同値です。各組の大きさを数えて盤上で足すことで、原稿の第1節で必要な計数式を得ます。
- Qlocal は「非単点領域数＋各点の組数の1を超える分の合計」です。Zlocal は「大きさ2の組数＋大きさ1の組数の2倍－4 Qlocal」です。原稿で使った極大ブロックを列挙する代わりに、この局所的な定義で式を直接証明しています。原稿のブロック分解との一般的な同値性は使いません。T は H + Z − T で相殺されるので、今回の統計量の定義では0に設定しています。
- [Contacts.lean](Contacts.lean) と [GroupCounts.lean](GroupCounts.lean) では、実際の黒の連結成分ごとに単点眼との接触、2×2内の黒3点と単点眼1点、対角の単点眼2点を数えます。全群の合計と盤全体の計数の一致を証明しています。
- [EyeOwners.lean](EyeOwners.lean) と [EyeCapacity.lean](EyeCapacity.lean) は、単点眼と黒群のために使う非単点眼に各2枠を割り当て、残りの非関節点候補を市松模様の色で区別します。領域と色の組への単射を構成し、二重に数えられないことを示します。ある眼を必要とする異なる黒群が n 個のとき、残る追加負担は max(0, 3n − 4) です。単独所有では0です。

### SATファイルとの対応

[FileSlices.lean](FileSlices.lean) の split_file は9ケースで条項列を再構成し、元の各ファイルとの一致を順番も含めて確認します。[Restore.lean](Restore.lean) の restore は、残りの条項を満たす変数を与えられれば、盤面から計算した値を使って全CNFを満たせることを示します。この部分は各ケースで次の61,359条項を扱います。残る28,247～57,223条項は今回の row_check が元のCNFと照合します。

| 条項の意味 | 条項数 |
|---|---:|
| 単点眼と盤端からの接続 | 2,210 |
| 外周の80候補、両立条件、最初の10候補からの選択 | 1,817 |
| 4石以下の黒群と、その境界を判定する補助変数 | 33,253 |
| 空点のラベルと局所的な強制条件 | 14,240 |
| 外周の区間の始点 | 664 |
| 黒の8近傍成分のラベル | 7,200 |
| 外周の損失 | 288 |
| 回転と反転についての辞書順の制約 | 1,687 |
| **小計** | **61,359** |

[OrbitChoice.lean](OrbitChoice.lean) は Mathlib のリストの辞書順と有限集合上の最大値の存在を使い、8通りの向きから代表を選びます。[RotateBoard.lean](RotateBoard.lean) は道、呼吸点、安全性、完璧性が保たれることを証明します。[LexRows.lean](LexRows.lean) と [PatternRows.lean](PatternRows.lean) が選択結果と条項を結び付けます。

[MinorData.lean](MinorData.lean) と [MinorProof.lean](MinorProof.lean) は、黒群、境界、補助変数の情報を検査し、元の安全性から小さい黒群の制約を導きます。make_small.py は抽出の補助に使いました。Lean側で検査するため、Pythonの出力が正しいという仮定を置いていません。ヒントの再生成は通常のビルドには不要です。

## 盤面の格子の性質

- Split.lean と Masks.lean で、連結な平面ハイパーマップの辺を二つに分けたときの成分数の関係を証明しました。基礎にあるのは四色定理の形式化で使われた格子、置換、オイラーの公式のライブラリです。四色で塗れるという結論は使いません。
- Project.lean と Grid13.lean で、13×13の盤を169個の正方形と盤外1個、格子の頂点196個、向き付き辺728本のモデルに対応付けました。Regions.lean の reach_iff は、空点の連結性が Board.lean の上下左右の道と一致することを示します。white_count は空点の領域と、孤立した黒石のマスおよび盤外を分けて数えます。
- Stencil.lean は各頂点に接する最大4マスの部分集合を列挙し、局所的な式を任意の盤面に拡張します。BoardEuler.lean の board_euler は、すべての黒配置について次の式を証明します。

~~~text
2r + 2b + 2A = 2 + 2h' + E + 2X + T
~~~

ここで r は塗る前の空点領域数、b は黒石数です。単点眼まで塗った後、A は塗りつぶされた2×2の数、E は塗られた点同士の辺を両向きに数えた値、X は対角に塗られた2×2の数、T は盤端の色の切り替わりの総数です。h' は補グラフの成分数から未使用の格子頂点と外側の1成分を除いた数です。count_pinned はこの引き算で負にならないことを示します。原稿の h（盤端に触れない黒の8近傍成分数）との一致は証明していません。下界には h' の非負性で足ります。

- Balance.lean と Boundary.lean は黒と空点の境界辺の計数、および単点眼を塗ったときの辺数と外周の色の切り替わりの変化を証明します。
- Cycles.lean は色を反転して同じオイラーの式を適用します。cycle_bound は黒で埋まった2×2の数が黒グラフの閉路階数以下であることを任意の盤面について示します。黒の成分数には regions (emptyAt b) を使います。

## 盤面と証明データの検査

- Board.lean は 169 点の上下左右の隣接を定義し、同色の道で到達できる集合を成分とします。安全性は自分の成分の呼吸点すべてに相手の石を置いた後、異なる二つの死んだ相手成分があることです。白については任意の非空な白石集合を量化します。
- Upper.lean の Go13.upper は Perfect board ∧ Count board = 56 です。board_matches_file はこの盤面と q_56.txt の対応を確認します。各黒群から二つの単点眼への道を距離が減ることで証明します。白の検査では、死んだ黒群に含まれ得る点のうち、関節点を隔てた側にさらに候補が必要な点を帰納的に排除します。残る 2 点は隣接するので、異なる二つの死んだ黒群に分かれません。Data.lean にある距離と切断の表は Lean 側で条件を検証します。
- Eyes.lean の safety_iff_eyes は任意の黒群の安全性と二つの眼領域の存在が同値であることを示します。Black.lean は呼吸点集合に課す制約を証明します。
- White.lean の candidates_clique は、黒に隣接しない非関節点が同じ空点成分に二つあれば、異なる限り必ず隣接することを証明します。Local.lean は局所条件から非関節性を導き、市松模様の同じ色について候補が一意になることを示します。
- Packing.lean は盤端の 80 候補を座標から作り、枝刈りの正当性と両立する候補数の上限 12 を証明します。12 を達成する候補集合も示します。この最大値は局所的な両立条件だけを課した場合の値です。
- Count.lean は接触数の仮定から群ごとの不等式を証明し、計数と配分の仮定から式 (7)、(8) を導きます。RimLabels.lean は外周の黒の成分に対するラベルの選び方と損失の上界を証明します。
- Case4.lean から Case12.lean は、同梱した DIMACS ファイルの各条項を Cert.lean で読み、LRAT 証明を Lean 標準ライブラリの LRAT.check で再検査して LRAT.check_sound を適用します。Go13.cases_unsat は 4 ≤ k ≤ 12 の全ケースをまとめた定理です。

## 出典とデータ

FourColor/ の20ファイルは Chris Emery による [The Four Colour Theorem in Lean 4](https://github.com/corun1024/4ct/tree/3db71e0a786a1f19be04c5266fe3d06fed216885) のうち、FourColor.GridMap の依存先を含む部分をそのまま収録しました。対応するMITライセンスは LICENSE にあります。四色定理のプロジェクト全体はこのビルドの対象外です。

reference/ は元の問題文、手書きの数学的議論と従来の Python 生成器です。旧資料の参照先には別配布の元の証明一式のファイルもあります。今回の Lean ビルドが読む証明データは cnf/ と proof4.txt ～ proof12.txt です。元の DRAT から drat-trim -L で得たテキスト LRAT を renumber.py で連番に直しました。ファイルを再生成する場合のみ元の .lrat が必要です。make_data.py は q_56.txt から Data.lean を再生成する任意の補助スクリプトです。
