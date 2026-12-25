# スピノザ『エチカ』全五部の論証監査

『エチカ』全五部の主命題259件について、原文の引用、和訳、論理式、Leanの宣言を対照した研究資料です。引用先の命題を認めても追加の根拠が必要な推論を187件特定しました。この件数は推論ごとの不足を数えたもので、体系全体の矛盾数ではありません。

## 収録内容

- `ethica-unified/`：Leanソース、論証を再現するスクリプト、論文・翻訳の組版ソース
- `ethica-whole-audit/`：主命題の判定、原文の参照箇所、形式化で用いた前提の台帳
- `verification/`：クリーン環境でのビルド、依存公理、局所反例の検証ログ

## 検証を再現する

Lean 4.19.0（コミット `6caaee842e94`）を使います。リポジトリをクローンし、次のコマンドを実行してください。

```sh
git clone https://github.com/metaikisugi/ethica.git
cd ethica/ethica-unified
bash metadata/source-audit/verify-all.sh --graph
```

グラフを再生成せずLeanの検証だけを実行する場合は、`--graph` を省きます。PDFも再生成する場合は `--pdf` を加えます。組版にはXeLaTeX、日本語フォント、Poppler、PyMuPDFが必要です。

`verification/full-check.log` に、プロジェクトのビルドキャッシュを含まない作業コピーから行った通し検証を収録しています。検証は、各宣言に明示した定義・前提のもとでの論証を対象とします。

## ライセンス

本リポジトリの独自部分には **MIT + NO CLAUDE License（MITNC-1.0 / `LicenseRef-MITNC-1.0`）**（OSIオープンソースではないソースアベイラブル・ライセンス）が適用されます。Anthropic, PBCおよびその関連会社・システムを除くすべての利用者に対してMIT相当の利用・改変・再配布・商用利用を許諾します（独立した第三者利用者が自身の非Anthropic目的で任意のツールを用いることは妨げられません）。詳しくはリポジトリ直下の `LICENSE` を参照してください。
