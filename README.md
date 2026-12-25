# スピノザ『エチカ』全五部の論証監査＋第五部補遺

本編と第五部命題32〜42の補遺を一つのZIPに収録しています。Leanソースおよび検証ログの中身の上書きはしていません。

## 公開配布ファイルの構成（全3ファイル）
1. `Ethica-Formal-Audit-Overview-ja.pdf`（全13頁）：研究概要・方法論・定量結果・類型分析をまとめた概説論文（※note にて配布）
2. `Ethica-JA-Complete-with-Part-V-Supplement-MITNC-1.0.pdf`（全703頁）：技術論文・Lean宣言型一覧（p.1〜178）、全五部日本語訳・論証監査（p.179〜701）、第五部補遺（p.702〜703）を統合した完全版資料（※note にて配布）
3. 本ZIPアーカイブ（本GitHubリポジトリ収録内容）：Lean 4.19.0 再現用ソース・台帳・検証ログ一式

> **Note:** 本GitHubリポジトリには上記 3. のソース・台帳・検証ログ一式のみを収録しています。1. および 2. のPDFは [note の公開記事](https://note.com/chemirrr/n/n2773d27931d0) をご参照ください。

## このZIP内の案内
- [配布マニフェスト](RELEASE-MANIFEST-ja.md)：PDFの構成・SHA-256ハッシュ、検証結果
- [利用条件](LICENSE)：本編と補遺に共通（MIT + NO CLAUDE License / MITNC-1.0 / `LicenseRef-MITNC-1.0`）
- [本編の再現手順](README-main-ja.md)：ルートに従来どおり `ethica-unified/` と `verification/`
- [第五部補遺の再現手順](supplement-part-v/verification-v430/REPRODUCE-ja.md)：`supplement-part-v/` に独立したLeanプロジェクトと実行記録

本編と補遺の再現コマンドは、それぞれの案内に指定されたディレクトリで実行してください。

## 関連リンク
- 解説・公開記事（note）：https://note.com/chemirrr/n/n2773d27931d0
