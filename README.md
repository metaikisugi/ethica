# スピノザ『エチカ』全五部の論証監査＋第五部補遺

スピノザ『エチカ』全五部・主命題259件（および関連経路70件）を Lean 4.19.0 で形式化・機械検証した論文PDF、全五部日本語訳・証明木、Leanソースおよび検証ログを一つのリポジトリ（`metaikisugi/ethica`）に収録しています。本編と第五部命題32〜42の補遺は中身を上書きせず独立して再現できるよう配置しています。

## リポジトリの主要構成
1. `Ethica-Formal-Audit-Overview-ja.pdf`（全13頁）：研究背景・先行研究比較・二層検証手法・定量結果・6類型分析・共通モデルと哲学的含意をまとめた概説論文
2. `Ethica-JA-Complete-with-Part-V-Supplement-MITNC-1.0.pdf`（全703頁）：技術論文・Lean宣言型一覧（p.1〜178）、全五部日本語訳・論証監査（p.179〜701）、第五部補遺（p.702〜703）を統合した完全版資料
3. `ethica-unified/`・`ethica-whole-audit/`・`verification/`：本編の Lean 4.19.0 ソース・前提台帳・検証ログ一式
4. `supplement-part-v/`：第五部命題32〜42の独立した Lean プロジェクトと検証ログ（727宣言）

## 案内ドキュメント
- [配布マニフェスト](RELEASE-MANIFEST-ja.md)：PDFの構成・SHA-256ハッシュ、検証結果
- [利用条件](LICENSE)：本編・補遺・PDFに共通（MIT + NO CLAUDE License / MITNC-1.0 / `LicenseRef-MITNC-1.0`）
- [本編の再現手順](README-main-ja.md)：`ethica-unified/` と `verification/` による再現方法
- [第五部補遺の再現手順](supplement-part-v/verification-v430/REPRODUCE-ja.md)：`supplement-part-v/` の再現方法

本編と補遺の再現コマンドは、それぞれの案内に指定されたディレクトリで実行してください。

## 関連リンク
- 解説・公開記事（note）：https://note.com/chemirrr/n/n2773d27931d0
