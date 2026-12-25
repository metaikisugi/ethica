# 追加検証の再現手順

この資料は『エチカ』初公開用配布物の差し替えではありません。第五部後半の追加検証に使ったソースと、その実行記録です。

Lean 4.19.0、Python 3、Bash を使用します。統合ZIPを展開したルート（`supplement-part-v/` が見える場所）で、Bash を使って次を実行してください。

```sh
cd supplement-part-v
lean --version
lake build
mapfile -t modules < <(sed -n 's/^import //p' metadata/source-audit/candidates/CompositeRecallInventory.lean)
lake build "${modules[@]}"
bash metadata/source-audit/candidates/verify-composite-model.sh
```

最後のコマンドは、検査用のコピーをLeanで読み込み、エラー・警告・`sorryAx`がなく、検査した宣言のカーネル公理依存が標準の3種（`propext`、`Classical.choice`、`Quot.sound`）以内であることを検査します。出力の命題対応表は、本編259主命題へのリンクの網羅を記録します。「元の証明を共有モデルで全て証明した」という集計ではありません。結果は `metadata/source-audit/candidates/composite-model-axioms.log` と `composite-model-coverage-v102.tsv` に出ます。

同梱の `verification-v430/model.log` は使用中の既存Lean環境で行った追加検証の実行記録です。配布ZIPを空の環境に展開したうえでの新規フルビルドと同一の主張ではありません。
