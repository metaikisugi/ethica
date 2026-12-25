#!/usr/bin/env python3
"""Replace the formal blocks, not Spinoza's statement/proof translation."""
from pathlib import Path
import re
root=Path(__file__).resolve().parent/'translation-source'
files={'II':'Ethica-Part-II-JA-Proof-Trees-Working.tex','III':'Ethica-Part-III-JA-Opening.tex',
       'IV':'Ethica-Part-IV-JA-Reading.tex','V':'Ethica-Part-V-JA-Reading.tex'}
index=[]
# Normalize the v132 malformed III.39 identifier before looking up the block.
bad_id='III.39比較の例では、避ける選択肢を認めたうえで差し控えへの努力が勝るように置いた。実際に何をしたかはこの順序からは決まらない。'
bad_path=root/'III'/files['III']
bad_source=bad_path.read_text()
if bad_id in bad_source:
    bad_path.write_text(bad_source.replace(bad_id,'III.39'))
heads=re.compile(r'(?m)^(?:\\Needspace\{[^}\n]+\}[ \t]*(?:\n[ \t]*\n)?)?(?:\\clearpage[ \t]*)?\\sub(?:sub)?section\*\{([^}\n]+)\}')
protected_fates = {'III.19','III.21','III.22','III.25','III.36c','III.42','III.45','III.51'}
excluded_fates = {'III.20','III.23','III.24','III.26','III.27c2','III.28','III.32','III.35','III.43','IV.19'}
def fate_scope(num, tex):
    if num not in protected_fates | excluded_fates:
        return tex
    suffix=r'_{\mathrm{p}}' if num in protected_fates else r'_{\mathrm{a}}'
    for predicate in ('PreservedImage','DestroyedImage','DepictsJoy','DepictsSadness'):
        tex=tex.replace(r'\mathrm{'+predicate+'}(',r'\mathrm{'+predicate+'}'+suffix+'(')
    return tex
def edit(part,label,num,equation,judge,tree,decl,source,drop=None):
    assert re.fullmatch(r"[IV]+\.\d+[a-zA-Z0-9.]*", num), (part, num, "invalid proposition key")
    assert all(ord(c) >= 32 or c in "\n\t" for c in equation+judge+tree), (part,num,"control characters")
    equation=fate_scope(num,equation)
    tree=fate_scope(num,tree)
    index.append((num,part,decl,source))
    path=root/part/files[part]
    text=path.read_text()
    hh=list(heads.finditer(text))
    match,= [i for i,x in enumerate(hh) if x[1]==label]
    start=hh[match].end()
    end=hh[match+1].start()
    boundary=re.search(r'(?m)^(?:\\clearpage[ \t]*)?\\section(?:\*)?\{',text[start:end])
    if boundary:
        end=start+boundary.start()
    original=text[start:end]
    marker='% Current-checked '+num
    if marker in original:
        assert decl in original or (num in {'III.25','III.26','IV.49'} and decl.removesuffix('Presented') in original)
        scoped=fate_scope(num,original)
        if scoped != original:
            path.write_text(text[:start]+scoped+text[end:])
            original=scoped
            end=start+len(scoped)
            text=path.read_text()
        if num in {'V.21','V.22','V.23','V.24','V.25','V.26','V.27','V.28','V.29','V.30','V.31','V.32','V.35','V.36','V.37','V.38','V.39','V.40','V.41','V.42','IV.62','IV.64','IV.65','IV.66','IV.67','IV.68','IV.69','IV.70','IV.71','IV.72','V.1','V.2','V.3','V.4','V.5','V.6','V.7','V.8','V.9','V.10','V.12','V.13','V.14','V.15','V.16','V.17','V.17c','V.18','V.19','V.20','V.28','IV.45','IV.47','IV.48','IV.49','IV.50','IV.51','IV.52','IV.53','IV.54','IV.56','IV.57','IV.58','IV.59','IV.60','IV.61','IV.28','IV.29','IV.30','IV.31','IV.31c','IV.32','IV.33','IV.34','IV.35','IV.36','IV.37','IV.38','IV.39','IV.40','IV.41','IV.42','IV.43','IV.44','IV.13','IV.14','IV.15','IV.16','IV.17','IV.18','IV.19','IV.20','IV.21','IV.22','IV.22c','IV.23','IV.24','IV.25','IV.26','IV.27','IV.1','IV.2','IV.3','IV.4','IV.5','IV.6','IV.8','IV.9','IV.9c','IV.10','IV.11','IV.12','IV.12c','III.50','III.51','III.52','III.53','III.54','III.55','III.56','III.57','III.58','III.59','III.36','III.37','III.38','III.39','III.40','III.41','III.42','III.43','III.44','III.45','III.46','III.47','III.49','III.22','III.23','III.24','III.25','III.26','III.27','III.27c1','III.28','III.29','III.30','III.31','III.32','III.33','III.34','III.35','III.16','III.17','III.18','III.19','III.20','III.21','III.1','III.2','III.4','III.10','III.12','III.13','III.14','III.15','II.3','II.6','II.15','II.41','II.42','II.44','II.45','II.46','II.47','II.48','II.31c','II.31','II.33','II.34','II.35','II.36','II.38','II.39','II.40'}:
            updated, n = re.subn(r'(?m)^\\textbf\{論証の判定\}\\quad [^\n]*', 
                lambda m: r'\textbf{論証の判定}\quad '+judge+r'\par', original, count=1)
            assert n == 1,(part,num)
            if num in {'III.25','III.26','IV.49','III.15','III.17','III.19','III.20','III.21','III.22','III.23','III.24','IV.8','IV.14','IV.15','IV.16','IV.64','V.17c'}:
                # Update only the machine-facing blocks; preserve the Latin/translation,
                # original argument, and linked bridge labels in the existing proof trees.
                eq = re.compile(r'\\begin\{equation\*\}[\s\S]*?\\tag\{'+re.escape(num)+r'\}\\end\{equation\*\}')
                updated, ne = eq.subn(lambda _: r'\begin{equation*}'+equation+r'\tag{'+num+r'}\end{equation*}', updated, count=1)
                assert ne == 1, (part,num,'equation')
                a = updated.index(r'\textbf{Lean経路の証明木}')
                b = updated.index(r'\end{equation*}',a)
                tree_old = updated[a:b]
                tree_new = tree_old.replace(r'\mathrm{Joy}(h,i)',r'\mathrm{Joy}(h,b,o,i)').replace(r'\mathrm{Sad}(h,i)',r'\mathrm{Sad}(h,b,o,i)')
                if num in {'III.25','III.26','IV.49'}:
                    tree_new = r'\textbf{Lean経路の証明木}\begin{equation*}\footnotesize '+tree
                    updated = updated.replace(decl.removesuffix('Presented')+'}',decl+'}')
                elif num == 'III.15':
                    tree_new = tree_new.replace(r'{\operatorname{Feels}(h,y,t)}\\[.7em]',r'{\operatorname{Recalls}(h,d,t)\land\operatorname{Feels}(h,y,t)}\\[.7em]')
                    tree_new = tree_new.replace(r'\text{中立的なきっかけ }e\quad\operatorname{Feels}(h,y,t)',r'\text{同じ過去の変状の組}\quad\operatorname{Recalls}(h,d,t)\quad\operatorname{Feels}(h,y,t)')
                elif num == 'III.17':
                    tree_new = tree_new.replace(r'{\operatorname{Love}(h,z,t)\quad\operatorname{Hate}(h,z,t)}',
                        r'{\begin{gathered}\operatorname{Love}(h,z,t)\quad\operatorname{Hate}(h,z,t)\\y_+\ne y_-\text{（喜びと悲しみの種別が異なる）}\quad\operatorname{EqualForce}(h,y_+,y_-,t)\text{（仮定）}\end{gathered}}')
                    tree_new = tree_new.replace(r'{\operatorname{Love}(h,z,t)\land\operatorname{Hate}(h,z,t)}',
                        r'{\begin{gathered}\operatorname{Love}(h,z,t)\land\operatorname{Hate}(h,z,t)\\{}\land y_+\ne y_-\land \operatorname{EqualForce}(h,y_+,y_-,t)\end{gathered}}')
                elif num == 'III.19':
                    tree_new = tree_new.replace(r'\text{命題12と}',r'\text{第二部命題17・第三部命題6と}')
                    tree_new = tree_new.replace(r'{\Gamma_{19}\quad\mathrm{Love}(h,e,t)}',r'{\Gamma_{19}\quad\mathrm{Love}(h,e,t)\quad\text{現前させる観念 }i}')
                elif num == 'III.20':
                    tree_new = tree_new.replace(r'\text{命題13と}',r'\text{第二部命題17・第三部命題6と}')
                    tree_new = tree_new.replace(r'{\Gamma_{20}\quad\mathrm{Hate}(h,e,t)}',r'{\Gamma_{20}\quad\mathrm{Hate}(h,e,t)\quad\text{現前させる観念 }i}')
                elif num in {'III.21','III.22','III.23','III.24'}:
                    for label in ('DepictsJoy','DepictsSadness'):
                        mode = 'p' if num in {'III.21','III.22'} else 'a'
                        tree_new = tree_new.replace(r'\mathrm{'+label+'}(', r'\mathrm{'+label+r'}_{\mathrm{'+mode+'}}(')
                elif num == 'IV.14':
                    tree_new = tree_new.replace(r'\mathrm{CounterState}(w,h,b,o,y)\land\mathrm{Rep}(i,b,o)\\\text{同じ作用からの強い対抗感情 }z', r'\mathrm{CounterState}(w,h,b,o,y)\land\mathrm{Rep}(j,b,o)\\\text{同じ作用からの強い対抗感情 }z')
                    tree_new = tree_new.replace(r'{\text{同じ身体に強い対抗感情 }z}',r'{\begin{gathered}\mathrm{CounterState}(w,h,b,o,y)\land\mathrm{Rep}(j,b,o)\\\text{同じ作用からの強い対抗感情 }z\end{gathered}}')
                elif num == 'IV.15':
                    tree_new = tree_new.replace(r'\mathrm{FromEval}(h,e,i,k,d)',r'\mathrm{FromEval}(h,e,b,o,i,k,d)')
                elif num == 'IV.16':
                    tree_new = tree_new.replace(r'\mathrm{StrongerDesire}(a,h,d_0,d_1)',r'\mathrm{StrongerComparedDesire}(h,t,a,c,d_0,d_1)')
                elif num == 'IV.64':
                    tree_new = tree_new.replace(r'{\text{当の悲しみの観念 }i\text{ と、それを意識する観念 }k}',r'{\mathrm{Sad}(h,b,o,i)\land\mathrm{Conscious}(h,i,k)}')
                updated = updated[:a]+tree_new+updated[b:]
            if updated != original:
                path.write_text(text[:start]+updated+text[end:])
        return
    if drop:
        assert hh[match+1][1]==drop
        end=hh[match+2].start()
    beginning=original.find(r'\begin{equation*}')
    if beginning < 0: beginning=len(original)
    demonstration=original.find(r'\textbf{証明の訳}')
    old_tree=original.find(r'\textbf{Lean経路の証明木}')
    if old_tree < 0: old_tree=len(original)
    native=original[demonstration:old_tree].strip() if demonstration >= 0 else ''
    anchors='\n'.join(re.findall(r'\\hypertarget\{[^{}]+\}\{\}',original[beginning:]))
    new=(original[:beginning]+marker+'\n'+anchors+'\n'+r'\begin{equation*}'+equation+r'\tag{'+num+r'}\end{equation*}'
      +'\n\n'+r'\textbf{論証の判定}\quad '+judge+r'\par'+'\n\n'+native+'\n\n'
      +r'\textbf{Lean経路の証明木}\begin{equation*}\footnotesize '+tree+r'\end{equation*}'
      +'\n\n'+r'\Needspace{5\baselineskip}\textbf{照合用Leanコード}\par'
      +'\n'+r'{\footnotesize\texttt{\detokenize{'+source+r'}}}\par'
      +'\n'+r'{\footnotesize\texttt{\detokenize{'+decl+r'}}}\par'+'\n\n')
    path.write_text(text[:start]+new+text[end:])

edit('II','命題3','II.3',
r'''\begin{aligned}G(g)\to\exists i\,(&\operatorname{Full}(i,g)\land E_\Box(\mu(i))\\&{}\land\forall d\,[I_G(d,\mu(i))\leftrightarrow d=g])\end{aligned}''',
'観念の形式的様態の必然存在と、それが神のうちにしかないことを同じ観念について示す。「しか」のためには、内在する先は実体だという補完が要る。観念そのものがただ一つだという命題4とは異なる。 神が任意の事物を任意の仕方で考え、その各観念が現にあるとしても、すべてを表す一つの包括観念は従わない。第一部命題35を適用する前に、その包括観念そのものが神の力の内にあることを示す必要がある。',
r'''\begin{gathered}\inferrule{\color{added}\text{内在先は実体}}{I_G(d,\mu(i))}{S(d)}\\[.6em]\inferrule{\text{第一部命題7・14の系1}}{S(d)\quad G(g)}{d=g}\\[.6em]\inferrule{\text{第一部命題15・35と等号置換}}{\text{同じ包括観念 }i\quad d=g}{E_\Box(\mu(i))\land I_G(d,\mu(i))}\end{gathered}''',
'ThroughII.II03','Ethica/Closed/PartII.lean',
drop='命題3の「神のうちにしかない」：実体を範囲とする補証')

edit('II','命題5','II.5',
r'''\begin{aligned}G(g)\land E(\mu(i))\to\exists a\,(&\operatorname{Thought}(a)\land\operatorname{Expl}(g,A(a),\mu(i))\\&{}\land\forall r(\operatorname{Expl}(g,r,\mu(i))\to r=A(a))\\&{}\land\forall d\,\neg\operatorname{Expl}(d,O(\operatorname{obj}(i)),\mu(i)))\end{aligned}''',
r'説明の資格を属性のもとでの $A(a)$ と、表象対象としての $O(o)$ に分ける。後者を排除することは、表象された当の存在者が別の資格でも原因になれないという意味ではない。様態の説明は属性を介するという補完を使う。',
r'''\begin{gathered}\inferrule{\color{added}\text{形式的様態の説明は属性を介する}}{\operatorname{Expl}(d,r,\mu(i))}{\exists a\,[r=A(a)\land\operatorname{FormalCause}(d,a,\mu(i))]}\\[.6em]\inferrule{\text{属性の限定と資格の区別}}{\operatorname{Thought}(a)\quad A(a)\ne O(\operatorname{obj}(i))}{\forall d\,\neg\operatorname{Expl}(d,O(\operatorname{obj}(i)),\mu(i))}\end{gathered}''',
'ThroughII.II05','Ethica/Closed/FormalIdeas.lean')

edit('III','命題1','III.1',
r'''\begin{aligned}H(h)\land E(h)\land P(h,i)\to{}&(\exists e\,O(h,i,e))\\
 &{}\land\forall e\bigl(O(h,i,e)\to[(Q(i)\to\operatorname{Act}(h,e))\\
 &\hspace{30mm}{}\land(\neg Q(i)\to\operatorname{Pass}(h,e))]\bigr)\end{aligned}''',
r'$H(h)$ は人間であること、$P(h,i)$ はその観念が現に知覚されること。$O(h,i,e)$ は、観念の形式的様態の効果がその精神で $e$ として実現されることを表す。形式的様態の効果と精神での効果は、同一の個物としては扱わない。 観念が当の精神に即して十全かどうかと、観念から生じた同じ効果を当の精神だけで十分に説明できるかどうかは別である。現に双方から効果が生じる場合でも、観念から効果の原因の資格へ移る規則がなければ、能動と受動は確定しない。 二人を置いた第二部のモデルをそのまま引き継ぎ、同じ第三部の定理を三つの知覚に適用した。最初の人では十全な観念による能動と不十全な観念による受動が併存する。二人目では身体の変状を表す十全な観念と精神の能動を明示した接続で結ぶ。身体変状、観念の様態がもつ効果、当の精神の能動はそれぞれ別である。',
r'''\begin{gathered}\inferrule{\text{第二部命題11の系・第一部命題36}}{P(h,i)}{\operatorname{Qua}(i,h)\quad\exists f\,F(\mu(i),f)}\\[.6em]\inferrule{\color{added}\text{有限精神への実現}}{\operatorname{Qua}(i,h)\quad F(\mu(i),f)}{\exists e\,O(h,i,e)}\\[.6em]\inferrule{\color{added}\text{説明範囲の接続}}{O(h,i,e)\quad Q(i)}{\operatorname{Act}(h,e)}
 \quad\inferrule{\color{added}\text{説明範囲の接続}}{O(h,i,e)\quad\neg Q(i)}{\operatorname{Pass}(h,e)}\end{gathered}''',
'ThroughIIIAgency.III01','Ethica/Closed/ScopedAgency.lean')

edit('V','命題22','V.22',
r'''\begin{aligned}\mathrm{FiniteDeterminate}(b)\to\exists g,i\,[&\mathrm{God}(g)\land\mathrm{RepEssence}(i,b)\land\mathrm{InGod}(g,\mu(i))\\&{}\land\mathrm{NecessaryAspect}(i,b)\land\mathrm{Eternal}(i)\land E_{\Box}(\mu(i))]\end{aligned}''',
r'身体の本質が神に依存することと、それを表す観念が必然的に存在することは別である。包括観念から取り出したこの同じ本質観念を神の思惟の力に属するものとする補完を置き、第一部命題35を適用する。 神の永遠の必然性から当の身体の本質が理解され、その同じ本質に神の観念が対応するとき命題は導ける。第一部命題16の一般的な産出を、この個別の身体の本質の永遠な概念へ移す条件を区別する。',
r'''\begin{gathered}\inferrule{\color{added}\text{本質観念の射影}}{\text{第一部命題25・公理4}\quad\text{第二部命題3}}{\mathrm{RepEssence}(i,b)\land\mathrm{InGod}(g,\mu(i))\land\mathrm{Eternal}(i)}\\[.6em]
\inferrule{\text{第一部命題35}}{\inferrule{\color{added}\text{神の思惟の力への包摂}}{\text{同じ本質観念 }i}{\mathrm{InPower}(\mu(i),g)}}{E_\Box(\mu(i))}\end{gathered}''',
'ThroughVEternal.V22','Ethica/Closed/EternalMind.lean')

edit('V','命題23','V.23',
r'''\begin{aligned}H(h)\land E(h)\land\mathrm{God}(g)\to\exists b,i\,[&\mathrm{DirectBody}(h,b)\land\mathrm{RepEssence}(i,b)\\&{}\land\mathrm{NecessaryAspect}(i,b)\land\mathrm{Eternal}(i)\\&{}\land\mathrm{MindEssence}(i,h)\land E_\Box(\mu(i))]\end{aligned}''',
r'同じ身体を直接の対象として特定し、その本質の観念を精神の本質へ結びつける。必然的に存在するものはこの観念の形式的様態であり、死後の時点に記憶が残ることは含めない。 神のうちに当の身体の本質を表す観念があることと、その観念がこの有限な精神の本質を構成することは別である。第二部命題13の現実に存在する直接対象の経路を、同じ主体の本質の永遠の相へ移すには根拠が要る。 二人を含む例では、同じ定理を各人に適用し、各人に属する別々の身体からその本質を表す観念を得た。相手の身体を自分の身体として代入しておらず、個人の記憶が時間の中で残ることも導いていない。 第二の人の身体の本質の観念が必然的にあることと、同じ身体が実在しない時点に個人的な想起がないことは、一つの記録で両立する。',
r'''\begin{gathered}\inferrule{\text{第二部命題13・本部命題22}}{H(h)\land E(h)\land\mathrm{God}(g)}{\mathrm{DirectBody}(h,b)\quad\mathrm{RepEssence}(i,b)\quad E_\Box(\mu(i))}\\[.6em]
\inferrule{\color{added}\text{同じ身体の本質が精神の本質に関与}}{\mathrm{DirectBody}(h,b)\quad\mathrm{RepEssence}(i,b)\quad\mathrm{NecessaryAspect}(i,b)}{\mathrm{MindEssence}(i,h)}\end{gathered}''',
'ThroughVEternal.V23','Ethica/Closed/EternalMind.lean')

edit('V','命題29','V.29',
r'''\begin{aligned}H(h)\land E(h)\land\mathrm{EternalRecognition}(h,x,i)\to{}&
 \neg\mathrm{ThroughDuration}(h,x,i)\\&{}\land\mathrm{ThroughEssence}(h,x,i)\end{aligned}''',
'命題23で同じ精神と身体について永遠の側面を得る。身体の持続による説明と身体の本質による説明で尽くされることは補完である。 時間に関わる身体の現実存在だけでは永遠の相を説明できない。そこからこの種の理解がすべて当の身体の本質を認識することだけを根拠とするには、本文が挙げる二つで経路が尽くされると示す必要がある。',
r'''\begin{gathered}\inferrule{\color{added}\text{二つの説明経路で尽くす}}{\text{本部命題23}\quad\mathrm{EternalRecognition}(h,x,i)}{\mathrm{ThroughDuration}(h,x,i)\lor\mathrm{ThroughEssence}(h,x,i)}\\[.6em]
\inferrule{\text{選言消去}}{\mathrm{ThroughDuration}(h,x,i)\lor\mathrm{ThroughEssence}(h,x,i)\quad\textcolor{added}{\neg\mathrm{ThroughDuration}(h,x,i)}}{\neg\mathrm{ThroughDuration}(h,x,i)\land\mathrm{ThroughEssence}(h,x,i)}\end{gathered}''',
'ThroughVEternalKnowledge.V29','Ethica/Closed/EternalKnowledge.lean')

edit('V','命題30','V.30',
r'''\begin{aligned}H(h)\land E(h)\land\mathrm{DirectBody}(h,b)&\land \mathrm{EternalRecognition}(h,h,j) \\
{}\land\mathrm{EternalRecognition}(h,b,i)\to\exists g\,[&\mathrm{God}(g)\land\mathrm{KnowsGod}(h,g,i)\\&{}\land\mathrm{KnowsInAndThrough}(h,g,i)]\end{aligned}''',
'本人自身とその直接の身体の認識が入力である。身体の現実存在は第二部命題13から得る。実際の神への依存と、本人がその観念のうちで依存を知ることの間には補完が要る。 観念やその対象が神に依存することと、精神がその観念のうちで自分の神への依存を知ることは別である。「神を通して」を依存の明示的な認識と読むなら、その意味を型の入力として明示する。',
r'''\begin{gathered}\inferrule{\text{第二部命題13・第一部命題15}}{E(h)\quad\mathrm{DirectBody}(h,b)}{\mathrm{InGod}(g,h)\land\mathrm{ThroughGod}(g,h)\land\mathrm{ThroughGod}(g,b)}\\[.6em]
\inferrule{\color{added}\text{その同じ観念における依存の自覚}}{\mathrm{ThroughEssence}(h,b,i)\text{（命題29）}\quad\text{神への依存}}{\mathrm{KnowsGod}(h,g,i)\land\mathrm{KnowsInAndThrough}(h,g,i)}\end{gathered}''',
'ThroughVEternalKnowledge.V30','Ethica/Closed/EternalKnowledge.lean')

edit('IV','命題22の系','IV.22c',
r'''\begin{aligned}\mathrm{FiniteDeterminate}(h)&\to\exists! P\,\forall e\,[P(e)\leftrightarrow\mathrm{EssenceEffect}(h,e)],\\
 \mathrm{FiniteDeterminate}(h)\land\mathrm{Virtue}(h,e)&\to\mathrm{DesireActualLife}(h)\land\mathrm{OfPersistence}(h,e)\\
 &{}\land\mathrm{Basis}(h,e)\land\forall p(\mathrm{OfPersistence}(h,p)\to\neg\mathrm{Prior}_h(e,p)).
 \end{aligned}''',
 r'唯一の作用条件 $P$ は $\mathrm{OfPersistence}(h,\cdot)$ である。現実的本質の作用をちょうど拾い出す条件の一意性であって、任意の概念上の基礎の一意性とは区別する。 同じ二人のモデルでは、各人の能動106・111について命題21を使い、その人の生への欲望と利益の基礎を得る。各人に一つしか能動がないという結論ではない。',
r'''\begin{gathered}\inferrule{\text{第三部命題7・述語外延性}}{\forall e\,(\mathrm{EssenceEffect}(h,e)\leftrightarrow\mathrm{OfPersistence}(h,e))}{P=\mathrm{OfPersistence}(h,\cdot)}\\[.6em]
\inferrule{\text{本部命題21・22と}\color{added}\text{利益への接続}}{\mathrm{Virtue}(h,e)\quad\mathrm{FiniteDeterminate}(h)}{\mathrm{DesireActualLife}(h)\land\mathrm{Basis}(h,e)}\end{gathered}''',
'ThroughIVVirtue.IV22cProfile / IV22cForVirtue','Ethica/Closed/PracticalConsequences.lean')

edit('IV','命題23','IV.23',
r'''\begin{aligned}&\mathrm{Human}(h)\land E(h)\land P(h,i)\land O(h,i,e)\\&\qquad\to[(\neg\mathrm{Adeq}(i)\to\neg\mathrm{Virtue}(h,e))\land(\mathrm{Adeq}(i)\to\mathrm{Virtue}(h,e))]\end{aligned}''',
r'$P$ は現に知覚された観念を、$O$ はその観念を由来とする同じ精神での作用を表す。非十全な観念が別の作用に関する徳まで排除するという意味ではない。 その作用を決定する観念が十全なら、当の作用は本人だけで説明される能動として徳に属する。その観念が非十全なら、当の作用は受動として本人だけでは説明できない。本人が別の非十全な観念も持つことから、別の作用の徳を排除する推論ではない。共通モデルでは、同じ人の十全な観念からの作用106には徳が成立し、非十全な観念からの受動5には成立しない。一方の判定を他方に移さない。',
r'''\begin{gathered}\inferrule{\text{第三部命題1・}\color{added}\text{自身の法則では説明できない}}{O(h,i,e)\quad\neg\mathrm{Adeq}(i)}{\neg\mathrm{Virtue}(h,e)}\\[.6em]\inferrule{\text{第三部命題1・}\color{added}\text{自身の法則による説明}}{O(h,i,e)\quad\mathrm{Adeq}(i)}{\mathrm{Virtue}(h,e)}\end{gathered}''',
'ThroughIVAgency.IV23','Ethica/Closed/PracticalAgency.lean')

edit('IV','命題24','IV.24',
r'''\begin{aligned}\mathrm{FiniteDeterminate}(h)\land\mathrm{Human}(h)\to[\mathrm{Virtue}(h,e)\leftrightarrow(&\mathrm{Reason}(h,e)\land\mathrm{LivesOwn}(h,e)\\&{}\land\mathrm{PreservesOwn}(h,e)\land\mathrm{Basis}(h,e))]\end{aligned}''',
'この作用が徳に属するときは、同じ有限な個体について、利益の基礎を命題22の系から得る。逆向きでは理性による条件から徳に移る補完を使い、残る三項を独立の根拠にはしない。 当の行為を生む根拠に限定すれば、自然の法則からの能動と理性による行為の対応を示せる。他方、その行為を「生きる」「保存する」と同じ意味で捉えることや、「自分の有用性を求める」を特定の基礎とすることには、それぞれの作用についての確認が要る。共通モデルでは、作用106について理性による方向づけ、自力で生きること、自己保存、利益の基礎が揃った。受動5を同じ理性的な作用とは認めない。別の作用7は本人の本性から従い、このモデルの徳・理性の代理条件・利益の基礎を満たすが、作用7そのものを生む観念は登録されていない。作用106にはその観念がある。したがって、「理性」と名付けた条件の成立から、作用を実際に生んだ十全な観念の存在までは導けない。',
r'''\begin{gathered}\inferrule{\text{本部命題22の系と}\color{added}\text{能動・理性の接続}}{\mathrm{Virtue}(h,e)}{\mathrm{Reason}(h,e)\land\mathrm{LivesOwn}(h,e)\land\mathrm{PreservesOwn}(h,e)\land\mathrm{Basis}(h,e)}\\[.6em]\inferrule{\color{added}\text{理性的作用はその人の本性で説明できる}}{\mathrm{Reason}(h,e)\quad\mathrm{Human}(h)}{\mathrm{Virtue}(h,e)}\end{gathered}''',
'ThroughIVVirtue.IV24 / ThroughIVAgency.IV24FromIdea','Ethica/Closed/PracticalConsequences.lean; PracticalAgency.lean')

edit('V','命題31','V.31',
r'''\begin{aligned}\Gamma_E(h,b,j,i)\to\exists g,a,k\,[&\mathrm{God}(g)\land H(a,g)\land\mathrm{Adeq}(k)\land\mathrm{AttributeSeed}(g,a,k)\\
&{}\land\mathrm{KnowsGod}(h,g,i)\\
&{}\land\forall q,x\,(\Delta(h,k,q,x)\to
  [\mathrm{Adeq}(q)\land\mathrm{AdequateCause}(h,\mu(q))])].
\end{aligned}''',
r'$\Gamma_E$ は現実の人間・その直接の身体・自己と身体の永遠の相における認識。$\Delta$ は十全な属性観念 $k$ から観念 $q$ が精神内で導出され、個物 $x$ の本質を説明すること。神を知った観念 $i$ と属性の観念 $k$ を同一視しない。因果への寄与とその精神だけでの説明は別の補完である。 精神が永遠の相で神を十全に知り、理解に適することと、その精神が当の個物の認識を生む十全な形相原因となることを分ける。同じ観念から実際に導出した例では原因関係を検査できるが、適性だけで特定の導出を主張しない。 二人を含む例では、第一の人の身体の本質の観念を出発点とし、同じ精神で導出された十全な観念と、第三部で確認した当の能動を結んだ。第二の人については、その身体の本質を表す観念が必然的に存在しても、その人が知覚するとは限らない。第二の人について、自分の身体と自分自身を永遠の相で捉える条件を別々に置いた。同じモデルの命題23・29・30と第四部命題23・24を用いて、神への依存の認識と、既に確かめた当の能動が徳として働くことを両立させた。身体の本質の観念があるだけでは、これらの認識条件は出ない。また、第一の人に使った導出関係には第二の人の導出が一つもない。第二の人についても、原文が直接引用する第二部命題46の別経路に、共通の特徴を延長属性として読む接続を明示すれば、出発点となる十全な観念を得る。その観念は、身体の変状を表す観念とも、自分の身体の本質を永遠の相で捉える観念とも異なる。ただし、出発点があっても、そこから個物の本質について当の結論を導いたことにはならない。 このモデルで第二の人の本性から生じる能動は、観念の形式的な担い手とは別の作用である。第二の人は登録されたどの観念の形式的な存在についても十全な原因にならない。したがって導出の関係だけを追加しても、第五部命題31が求める当の観念の十全な原因は得られない。別経路では、実際の導出について第二部命題40が保証する十全性と、同じ人がその観念の原因として寄与し十分であることを、別々の根拠にした。',
r'''\begin{gathered}\inferrule{\text{本部命題30・第二部命題46と47・}\color{added}\text{属性への接続}}{\Gamma_E(h,b,j,i)}{\exists g,a,k\, [\mathrm{KnowsGod}(h,g,i)\land\mathrm{AttributeSeed}(g,a,k)\land\mathrm{Adeq}(k)]}\\[.6em]\inferrule{\text{第二部命題40と}\color{added}\text{説明の十分性}}{\mathrm{Adeq}(k)\quad\Delta(h,k,q,x)\quad\text{本部命題23・29}}{\mathrm{Adeq}(q)\land\mathrm{AdequateCause}(h,\mu(q))}\end{gathered}''',
'ThroughVEternalKnowledge.V31','Ethica/Closed/IntuitiveDerivation.lean')

edit('V','命題33','V.33',
r'\Gamma_E\to\exists g,a,k\,[\mathrm{Seed}(g,a,k)\land\forall q,x\,(\Delta(h,k,q,x)\to\mathrm{EternalLoveOf}(h,g,q))]',
r'$\mathrm{Seed}$ は神であること、属性を示す十全な観念を含む。$\mathrm{EternalLoveOf}$ は自己の観照、神への知的愛、その愛の永遠性を合わせたもの。第一部公理3だけでは根拠の永遠性を効果へ移せない。 共通モデルでは、本質を表す当の観念による知的愛に永遠の相が付く。この相はモデルで本質の標識を通じて規定しており、第一部公理3だけで導いたわけではない。',
r'''\begin{gathered}\inferrule{\text{本部命題32の系}}{\Gamma_E\quad \Delta(h,k,q,x)}{\mathrm{IntellectualLove}(h,g,q)}\\[.6em]\inferrule{\color{added}\text{永遠の根拠を知的愛へ継承}}{\mathrm{IntellectualLove}(h,g,q)\quad\mathrm{EternalGround}(q)}{\mathrm{EternalLove}(q)}\end{gathered}''',
'ThroughVEternalKnowledge.V33','Ethica/Closed/IntellectualLoveAspects.lean')

edit('V','命題35','V.35',
r'\mathrm{God}(g)\to\exists j\,[\mathrm{SelfView}(g,j)\land\mathrm{IntellectualLove}(g,g,j)\land\mathrm{Infinite}(j)]',
'第二部命題3で得る包括観念そのものを使い、神自身が己を原因として認識することと、その充足に伴う無限性を補完する。無限性を自然数の度合いには置き換えない。 無限の完全性は、より完全になる移行ではない。知的愛を移行によらない完全性にも用いるなら、第五部命題33備考に沿いその意味を区別する。神の完全性が無限であることと愛の強度が無限であることも同一視しない。',
r'''\begin{gathered}\inferrule{\text{第二部命題3・第一部命題7}}{\mathrm{God}(g)}{\exists j\,[\mathrm{Full}(j,g)\land E_\Box(\mu(j))\land \mathrm{InGod}(g,\mu(j))]}\\[.6em]\inferrule{\color{added}\text{神の自己認識とその無限性}}{\text{同じ包括観念 }j}{\mathrm{SelfView}(g,j)\land\mathrm{IntellectualLove}(g,g,j)\land\mathrm{Infinite}(j)}\end{gathered}''',
'ThroughVEternalKnowledge.V35','Ethica/Closed/IntellectualLoveAspects.lean')

edit('V','命題37','V.37',
r'\Gamma_E\to\exists g,a,k\,[\mathrm{Seed}(g,a,k)\land\forall q,x\,(\Delta(h,k,q,x)\to\forall y\,[\neg\mathrm{Contrary}(y,q)\land\neg\mathrm{Removes}(y,q)])]',
'命題33が扱う永遠の愛についての結論である。その愛に反することが、同じ真理を偽にすることになるという補完を使う。記憶や時間内の感情を失わないとは言わない。 同じ相で必然に真であるものを偽にする消滅は認められない。時間のある時点で別の働きが妨げられることにもこの比較を適用できるわけではない。備考の、第四部公理は時と場所に関係づけた個物を扱うという限定を保つ。 共通モデルでは知的愛の永遠の相は、同じ人が時間内に別の作用を受動として被ることと両立する。時間内の受動や記憶の不滅は結論しない。',
r'''\begin{gathered}\inferrule{\text{本部命題33と}\color{added}\text{永遠の根拠は真理}}{\mathrm{EternalLoveOf}(h,g,q)}{\mathrm{TrueUnderAspect}(q)}\\[.6em]\inferrule{\color{added}\text{真理は偽にならない}}{\mathrm{TrueUnderAspect}(q)\quad[\mathrm{Contrary}(y,q)]^1}{\bot}\\[.6em]\inferrule{\text{背理法と}\color{added}\text{除去は反対を含む}}{\neg\mathrm{Contrary}(y,q)}{\neg\mathrm{Removes}(y,q)}\end{gathered}''',
'ThroughVEternalKnowledge.V37','Ethica/Closed/IntellectualLoveAspects.lean')

edit('V','命題42','V.42',
r'''\begin{aligned}
 \Gamma_E\to\exists g,a,k\,[&\mathrm{Seed}(g,a,k)\\
 &{}\land\forall q,x\,(\Delta(h,k,q,x)\to[
  \mathrm{Blessed}(h,g,q)\land\mathrm{VirtueInAct}(h,q)\\
 &\hspace{12mm}{}\land\mathrm{CanRestrain}(h,q)\land\neg\mathrm{RewardForRestraint}(h,q)])].
 \end{aligned}''',
'命題32の系により得た同じ知的愛を使う。至福が徳の報いではないことと、至福における能動が感情を抑える能力を与えることは別の接続である。後者は完全な制御を主張しない。 第三種認識から知的な愛が生じるという第五部命題32を認めても、愛が強いほど理解が増すという逆向きの比較は出ない。理解が至福と抑制する能力を支えることと、実際の抑制と至福との因果の向きも別に確認する。',
r'''\begin{gathered}\inferrule{\text{本部命題32の系・}\color{added}\hyperlink{SB-V-42c}{\text{至福}}\text{・}\hyperlink{SB-V-42d}{\text{知的愛の能動}}}{\Gamma_E\quad\Delta(h,k,q,x)}{\mathrm{Blessed}(h,g,q)\land\mathrm{ActiveLove}(h,q)}\\[.6em]\inferrule{\color{added}\text{能動・充足からの接続}}{\mathrm{ActiveLove}(h,q)\quad\mathrm{Fulfillment}(h,q)}{\mathrm{VirtueInAct}(h,q)\land\mathrm{CanRestrain}(h,q)\land\neg\mathrm{RewardForRestraint}(h,q)}\end{gathered}''',
'ThroughVEternalKnowledge.V42','Ethica/Closed/FreedomFromIntuition.lean')

edit('II','命題7','II.7',
r'''\begin{aligned}E(x)\land E(y)\to\bigl[C(x,\mathrm{ex}(y))\leftrightarrow
  \exists i,j\,(&\operatorname{obj}(i)=\mathrm{ex}(x)\land\operatorname{obj}(j)=\mathrm{ex}(y)\\
  &{}\land I_{\to}(i,j))\bigr].\end{aligned}''',
'任意の現実の対象どうしについて、因果辺と観念側の対応する辺は両向きに移せる。実在する対象一つごとに存在を表す観念があるという補完を置く。有限の因果鎖全体にも拡張できるが、ここでは本質の標識や実在しない対象については述べない。',
r'''\begin{gathered}\inferrule{\color{added}\text{表象被覆}}{E(x)\quad E(y)}{\exists i,j\,[\operatorname{obj}(i)=\mathrm{ex}(x)\land\operatorname{obj}(j)=\mathrm{ex}(y)]}\\[.6em]\inferrule{\text{第一部公理4と}\color{added}\text{対応の補完}}{\operatorname{obj}(i)=\mathrm{ex}(x)\quad\operatorname{obj}(j)=\mathrm{ex}(y)}{C(x,\mathrm{ex}(y))\leftrightarrow I_{\to}(i,j)}\end{gathered}''',
'ThroughII.II07Actual / II07ActualPaths','Ethica/Closed/ParallelRepresentation.lean')

edit('III','命題2','III.2',
r'''\begin{aligned}&\mathrm{Body}(b)\land E(b)\land E(\mu(i))\\
 &{}\to\neg\mathrm{BodyDeterminesThinking}(b,i)\land\neg\mathrm{ThinkingDeterminesBody}(i,b,o)\end{aligned}''',
'身体と観念を現実に存在するものとして扱う。異なる属性の区別と、もし他属性のものが決定するならその属性による形式的原因になるという接続を置く。身体と観念の対応そのものは否定しない。 神が様態を説明する属性が一つに限られることだけでは、有限な身体様態から思惟様態への因果辺、または逆の辺を排除できない。有限な決定因にもその属性のもとの説明が必ず移るなら、引用された排他性が両方向に効く。',
r'''\begin{gathered}\inferrule{\text{第二部命題5と}\color{added}\hyperlink{SB-III-02b}{\text{身体側の形式因への移行}}}{\mathrm{BodyDeterminesThinking}(b,i)\quad\text{身体の説明は延長による}}{\bot}\\[.6em]
\inferrule{\text{第二部命題6と}\color{added}\hyperlink{SB-III-02c}{\text{思惟側の形式因への移行}}}{\mathrm{ThinkingDeterminesBody}(i,b,o)\quad\text{観念の説明は思惟による}}{\bot}\end{gathered}''',
'ThroughII.III02','Ethica/Closed/ScopedAgency.lean')

edit('III','命題3','III.3',
r'''\begin{aligned}\Gamma(h,g)\land\mathrm{Prox}(h,e)\to{}&
 (\mathrm{Act}(h,e)\to\exists i[P(h,i)\land O(h,i,e)\land Q(i)])\\
 &{}\land(\mathrm{Pass}(h,e)\to\exists i[P(h,i)\land O(h,i,e)\land\neg Q(i)])\end{aligned}''',
r'$\Gamma$ は現実の人間と神の存在に関する条件、$\mathrm{Prox}(h,e)$ は当の効果を至近の精神的作用として指定する条件。複合観念から、この作用に対応する観念の由来を見つけることは補完である。',
r'''\begin{gathered}\inferrule{\text{第二部命題15と}\color{added}\text{至近の由来}}{\mathrm{Prox}(h,e)\quad\text{その精神の複合観念}}{\exists i\,[P(h,i)\land O(h,i,e)]}\\[.6em]\inferrule{\text{本部命題1と能動・受動の排他性}}{P(h,i)\quad O(h,i,e)}{(\mathrm{Act}(h,e)\to Q(i))\land(\mathrm{Pass}(h,e)\to\neg Q(i))}\end{gathered}''',
'ThroughIIIAgency.III03','Ethica/Closed/ScopedAgency.lean')

edit('V','命題32の系','V.32c',
r'\Gamma_E\to\exists g,a,k\,[\mathrm{Seed}(g,a,k)\land\forall q,x\,(\Delta(h,k,q,x)\to[\mathrm{SelfView}(h,q)\land\mathrm{IntellectualLove}(h,g,q)])]',
'第五部命題32が与える自己の認識・充足・原因としての神をそのまま用いる。原因としての神を永遠と捉え、この愛は現前する像だけに基づかないとする条件を明示すると、知的な愛の定義を満たす。',
r'''\inferrule{\text{第五部命題32と}\ \color{added}\text{現前する像だけに基づくのではない}}
 {\mathrm{SelfView}(h,q)\quad\mathrm{Fulfilled}(h,q)\quad\mathrm{EternalCause}(h,g,q)}
 {\mathrm{IntellectualLove}(h,g,q)}''','ThroughVEternalKnowledge.V32c','Ethica/Closed/IntuitiveDerivation.lean')

edit('V','命題36','V.36',
r'''\begin{aligned}
 \Gamma_E\land\mathrm{FiniteDeterminate}(h)\to{}&\\
 \exists g,a,k,j\,[&\mathrm{Seed}(g,a,k)\land\mathrm{IntellectualLove}(g,g,j)\\ &{}\land\mathrm{Infinite}(j)\\
 &{}\land\forall q,x(\Delta(h,k,q,x)\to[\mathrm{IntellectualLove}(h,g,q)\\ &\hspace{12mm}{}\land\mathrm{EternalLove}(q)\\
 &\hspace{13mm}{}\land\mathrm{RestrictedActivity}(h,g,q,j)])].
 \end{aligned}''',
'有限な側の愛と神の無限な自己愛を、同じ作用を人間精神に即して限定的に説明する関係で結ぶ。ここで有限側は知的愛とその永遠性を含み、二つの観念を数的に同じ個体とはしない。 有限な精神の作用と神の自己認識が同じ原因・対象から説明されても、一方が他方を有限な側から説明した同じ作用であることは別である。「当の精神を通して」という限定で作用が一致する規約を明示する。系の同一性は別途検査する。 二人を含む同じ記録上で、第一の人の認識と能動を保ち、その認識による有限な知的愛を神の自己愛の限定された現れとして扱う経路を検証した。ここでも二つの観念は異なる。第二の人は神への依存を認識し、徳に基づく行為もする。しかし、このモデルで知的愛を説明する十全な導出は第一の人だけに登録しているため、第二の人の認識と行為だけでは知的愛は成立しない。これは現在の導出規則の範囲であり、第二の人に別の導出を与えられないという結論ではない。',
r'''\begin{gathered}\inferrule{\text{本部命題33・35、第一部命題14の系1}}{\Gamma_E\quad\Delta(h,k,q,x)}{\mathrm{IntellectualLove}(h,g,q)\quad\mathrm{IntellectualLove}(g,g,j)}\\[.6em]\inferrule{\color{added}\text{一つの神の働きを有限な側から説明}}{\text{同じ神のもとでの有限な愛と無限な愛}}{\mathrm{RestrictedActivity}(h,g,q,j)}\end{gathered}''',
'ThroughVEternalKnowledge.V36','Ethica/Closed/IntellectualLoveAspects.lean')

edit('V','命題38','V.38',
r'''\begin{aligned}
 \Gamma_E\land K_s\subsetneq K_t\to\exists g,a,k\,[&\mathrm{Seed}(g,a,k)\land (\mathrm{Classified}(h,k,K_t,j)\to{}\\ &\bigl[\forall x\in K_t\,\forall y\,\neg\mathrm{Removes}(y,j(x))\bigr.\\
 &\bigl.{}\land\mathrm{MoreBadPassivity}(h,s,t)\land\mathrm{MoreFear}(h,s,t)\bigr])].
 \end{aligned}''',
r'同じ精神について、$K_s,K_t$ を比較する認識内容の集合、$j(x)$ を内容 $x$ の照合観念とする。各内容は第二種認識として必然性を理解するか、当の属性観念から第三種認識として導かれる。保たれる内容が増えることだけでは、別の原因で生じる受動や死への恐れの減少は出ない。二つの比較は追加前提に分ける。 害されない部分が増えても、時間的な部分での恐れや苦痛が同じ強度で生じうる。害されない側の大きさから、恐れを含む精神全体の経験の程度へ移す比較が要る。 共通モデルでは十全な認識と身体の持続に伴う想起を別々に確認した。記憶された外物自体はその時点では存在しない。これで認識の全体に占める不滅の部分の大小が分かるわけではない。',
r'''\begin{gathered}
 \inferrule{\text{第二部命題44・本部命題29と}\color{added}\text{必然性から永遠の相へ}}
 {\text{第二種認識}}{\text{身体の持続に依存しない認識}}\\[.7em]
 \inferrule{\color{added}\hyperlink{SB-V-38b}{\text{SB-V-38b}}}{\text{同じ第二種認識が身体の持続に依存しない}}{\forall y\,\neg\mathrm{Removes}(y,j(x))}\\[.7em]
 \inferrule{\text{本部命題37}}
 {\text{第三種認識}}{\forall y\,\neg\mathrm{Removes}(y,j(x))}\\[.7em]
 \inferrule{\color{added}\hyperlink{SB-V-38c}{\text{SB-V-38c}}\quad\hyperlink{SB-V-38d}{\text{SB-V-38d}}}
 {\text{全 }x\in K_t\text{ の非除去}\quad K_s\subsetneq K_t}
 {\mathrm{MoreBadPassivity}(h,s,t)\land\mathrm{MoreFear}(h,s,t)}
 \end{gathered}''',
'ThroughVEternalKnowledge.V38','Ethica/Closed/PreservedCognition.lean')

edit('V','命題39','V.39',
r'''\begin{aligned}
 \Gamma_E\land r(b,x)<r(b,y)\to{}&\mathrm{PrincipalPartEternal}(h)\land\exists g,e,q\,[\mathrm{God}(g)\\
 &{}\land\mathrm{PrincipalLoveEpisode}(h,g,e)\land\mathrm{IntellectualAspectOf}(e,q)\\
 &{}\land\mathrm{IntellectualLove}(h,g,q)\land\mathrm{EternalLoveAspect}(q)].
 \end{aligned}''',
r'$r(b,x)<r(b,y)$ は同じ身体 $b$ の二状態における応答範囲の比較。身体の能力と主要な愛から、第三種認識はそのままでは出ない。主要な愛 $e$ の知的な側面 $q$ が、本部命題33の導出に実際に含まれるとする補完を置く。自己と身体を永遠の相のもとに理解することは $\Gamma_E$ に明示される。「最大」をここでは主要性として読み、量的な最大を証明するわけではない。 神への愛が精神の注意を最も強く占めることと、それが精神の構成のうち最大の部分であることは別である。注意上の卓越と構成上の大きさを結ぶ条件、身体の能力の広さから当の受動の減少へ移る条件を分ける。 共通モデルでは身体の二つの働きを同じ観念が表し、知的愛への経路もある。しかし働きの数と永遠の認識内容の数や、その愛が占める割合を同一視しない。',
r'''\begin{gathered}
 \inferrule{\text{第四部命題38と}\color{added}\text{配列・関係づけ・主要性の接続}}
 {r(b,x)<r(b,y)\quad\Gamma_E}{\mathrm{PrincipalLoveEpisode}(h,g,e)}\\[.7em]
 \inferrule{\color{added}\text{主要な愛の知的な根拠}}
 {\mathrm{PrincipalLoveEpisode}(h,g,e)\quad\mathrm{Seed}(g,a,k)}{\mathrm{IntellectualAspectOf}(e,q)\quad\Delta(h,k,q,z)}\\[.7em]
 \inferrule{\text{本部命題33と}\color{added}\text{主要な部分への移行}}
 {\Delta(h,k,q,z)\quad\mathrm{IntellectualAspectOf}(e,q)}
 {\mathrm{PrincipalPartEternal}(h)}
 \end{gathered}''',
'ThroughVEternalKnowledge.V39','Ethica/Closed/BodilyPrincipalLove.lean')

edit('V','命題40','V.40',
r"""\begin{aligned}
 x<_{P}y &\to (x<_{A}y\land y<_{D}x),\\
 x<_{A}y &\to x<_{P}y.
 \end{aligned}""",
r'$P,A,D$ は完全性、能動、受動を比較する関係。数値に限らない。完全性の二方向の厳密順序と同程度の場合で尽くすことを補完し、同程度なら能動は増えず、逆順なら能動も逆順とする。 完全性と能動が同じ範囲で全順序をなし、完全性が等しいとき能動も等しいなら、厳密な順序の保存から逆向きも言える。能動と受動の分類だけではこの比較条件や両方の量の関係は出ない。 共通モデルで能動106には十全な観念、受動5には不十全な観念の由来を使って、別々に位置づけた。人の完全性を比較する総合尺度は置いていない。',
r'\inferrule{\text{三場合の排除}}{x<_{A}y\quad\textcolor{added}{x<_{P}y\lor x\sim_P y\lor y<_{P}x}}{x<_{P}y}',
'ComparisonOfPerfection.V40','Ethica/Closed/PracticalIndependence.lean')

edit('V','命題41','V.41',
r'''\begin{gathered}
 \Gamma(h,e)\land\neg K_c(h)\land K_d(h)\land
 \mathrm{HasReason}_c(h,e)\land\mathrm{HasReason}_d(h,e)\\
 {}\Longrightarrow c\ne d\land\mathrm{PersistenceEffect}(h,e)
 \land\mathrm{UtilityBasis}(h,e)\\[-.2em]
 {}\land\mathrm{Priority}_c(h,e)\land\mathrm{Priority}_d(h,e).
 \end{gathered}''',
r'$\Gamma(h,e)$ は $h$ が有限な人間で、作用 $e$ がその人の徳の行使であること。$K_c(h)$ は場面 $c$ における精神の永遠性の知識を表す。知識のない場面とある場面を分け、両方で同じ実践的根拠を利用できるとき、同じ行為は両方で優先される。実践的根拠へのアクセスは永遠性を知らないだけでは得られない。精神が実際に滅びると仮定したときの結論でもない。 第四部の経路は、精神が永遠だという知識を入力としていない。同じ実践的な根拠を保ったまま永遠性についての知識だけを変えても、当の徳に優先を与える経路は使える。 共通モデルの同じ徳ある行為106に対し、永遠性を知る場合と知らない場合を区別し、同じ実践的な根拠を保っているときに両方で優先する経路を得た。根拠が失われても優先が続くという結果ではない。',
r'''\begin{gathered}
\inferrule{\text{第四部命題22の系・命題24}}
 {\Gamma(h,e)}
 {\mathrm{PersistenceEffect}(h,e)\land\mathrm{UtilityBasis}(h,e)
 \land\mathrm{FromReason}(h,e)\land\mathrm{Preserves}(h,e)}\\[.6em]
\inferrule{\color{added}\hyperlink{SB-V-41a}{\text{同じ実践的根拠で優先する}}}
 {\text{上の作用の根拠}\quad \mathrm{HasReason}_c(h,e)\quad\mathrm{HasReason}_d(h,e)}
 {\mathrm{Priority}_c(h,e)\land\mathrm{Priority}_d(h,e)}
\end{gathered}''',
'ThroughIVVirtue.V41FromRetainedGrounds','Ethica/Closed/PracticalIndependence.lean')

edit('II','命題9の系','II.9c',
r'''\begin{aligned}\Gamma_{9c}(g,x,o,j)\to\exists i,p\,[&\operatorname{RepOcc}(i,x,o)\land E(\mu(i))\land I_G(g,\mu(i))\\
 &{}\land I_\to(j,i)\land\operatorname{obj}(p)=\mathrm{ex}(x)\land
 C(\mu(p),\mathrm{ex}(\mu(i)))].
 \end{aligned}''',
r'$\Gamma_{9c}$ は、神 $g$、現実に存在する有限な対象 $x$、そこで生じる出来事 $o$、その対象の存在を表す観念 $j$ を指定する。神のうちにあるのは、当の出来事を表す観念の形式的様態である。出来事の現実存在と永遠性は区別する。',
r'''\begin{gathered}\inferrule{\text{本部命題3と}\color{added}\text{包括観念から出来事への射影}}{\Gamma_{9c}}{\operatorname{RepOcc}(i,x,o)\land E(\mu(i))}\\[.6em]
 \inferrule{\text{第一部命題14の系1・命題15}}{E(\mu(i))}{I_G(g,\mu(i))}\\[.6em]
 \inferrule{\text{本部命題7・9と}\color{added}\text{因果の同じ対象への限定}}{\operatorname{RepOcc}(i,x,o)\quad\operatorname{obj}(j)=\mathrm{ex}(x)}{I_\to(j,i)\land\operatorname{obj}(p)=\mathrm{ex}(x)\land C(\mu(p),\mathrm{ex}(\mu(i)))}\end{gathered}''',
'ThroughIIConstitution.II09c','Ethica/Closed/ConstitutivePerception.lean')

edit('II','命題12','II.12',
r'''\begin{aligned}\Gamma(h,g)\to\exists j,x\,[&\operatorname{Primary}(j,h)\land E(\mu(j))\land\operatorname{obj}(j)=\mathrm{ex}(x)
 \land\operatorname{Finite}(x)\\
 &{}\land\forall o\,(\operatorname{Occ}(x,o)\to\exists i\,Q(h,g,i,x,o))].
 \end{aligned}''',
r'$\Gamma$ は現実に存在する人間と神の条件。$Q$ は、同じ出来事を表す観念の様態が現に存在し、神のうちにあり、当の精神という資格において神にあり、その精神がそれを知覚するという連言。別の精神が観察する場合や、全世界で出来事が存在するという主張は含めない。',
r'''\begin{gathered}\inferrule{\text{本部命題11}}{\Gamma(h,g)}{\operatorname{Primary}(j,h)\land E(\mu(j))\land\operatorname{obj}(j)=\mathrm{ex}(x)}\\[.6em]
 \inferrule{\text{本部命題9・11の系と}\color{added}\text{同じ対象の精神への接続}}{\operatorname{Primary}(j,h)\quad\operatorname{Occ}(x,o)}{\exists i\,Q(h,g,i,x,o)}\end{gathered}''',
'ThroughIIConstitution.II12','Ethica/Closed/ConstitutivePerception.lean')

edit('II','命題13','II.13',
r'''\begin{aligned}\Gamma(h,g)\to\exists b,j\,[&\operatorname{Body}(b)\land\operatorname{Finite}(b)
 \land\operatorname{Primary}(j,h)\land\operatorname{obj}(j)=\mathrm{ex}(b)\\
 &{}\land\operatorname{DirectBody}(h,b)\land\forall x(\operatorname{DirectBody}(h,x)\to x=b)\\
 &{}\land\forall o(\operatorname{Occ}(b,o)\to\exists i\,Q^{\prime}(h,i,b,o))].
 \end{aligned}''',
r'$Q^{\prime}$ は出来事を表し現に存在する観念で、その精神という資格において神にあり、その精神が知覚することをいう。感覚で示された身体を同定した後、別の直接対象を仮定して排除する。別対象の効果を公理5に反する知覚に移す箇所は補完である。',
r'''\begin{gathered}\inferrule{\text{感覚の身体・本部命題11・9の系}}{\Gamma(h,g)}{\operatorname{Body}(b)\quad\operatorname{DirectBody}(h,b)}\\[.6em]
 \inferrule{\text{本部命題12・公理5と}\color{added}\text{別対象の効果の移送}}{\operatorname{DirectBody}(h,x)\quad[x\ne b]^1}{\bot}\\[.6em]
 \inferrule{\text{本部命題12}}{\operatorname{DirectBody}(h,b)\quad\operatorname{Occ}(b,o)}{\exists i\,Q^{\prime}(h,i,b,o)}\end{gathered}''',
'ThroughIIConstitution.II13','Ethica/Closed/ConstitutivePerception.lean')

edit('II','命題15','II.15',
r'''\begin{aligned}
 \Gamma(h,g)\to\exists b,j,p,i\,[&\operatorname{Body}(b)\land\operatorname{DirectBody}(h,b)
 \land\operatorname{Primary}(j,h)\land\operatorname{obj}(j)=\mathrm{ex}(b)\\
 &{}\land\operatorname{Inj}(p)\land\operatorname{Inj}(i)\\
 &{}\land\forall a\,[\operatorname{BodyPart}(p_a,b)\land
        \operatorname{obj}(i_a)=\mathrm{ex}(p_a)\land\operatorname{ProperIdeaPart}(i_a,j)]].
 \end{aligned}''',
r'$p,i$ は身体の多様性を表す同じ有限添字上の列。別の身体部分 $p_a$ と $p_c$ を表す観念は、存在の標識を取り出すと異なる。因果関係だけから観念の真部分は得られず、包含と因果を組成へ結ぶ補完が要る。 二人を含むモデルの第二の身体では、神を除く存在原因は高々一つである。したがって、身体の各部分に異なる存在原因を要求するこの補完では、二部分を同じモデル上で検査できない。局所例では、入れ子になった身体の部分にすべて観念があり、因果順序が対応していても、全体の観念にそれらが含まれない。命題7を組成の対応まで含めて読むなら、その例は適用されない。別経路では、直接の存在原因を増やさず、身体の二部分を別に指定した上で、それぞれの観念が全体の観念の部分になるための補完を置いた。',
r'''\begin{gathered}\inferrule{\text{本部命題13・身体論の要請1}}{\Gamma(h,g)}{\operatorname{DirectBody}(h,b)\quad\operatorname{Inj}(p)}\\[.6em]
 \inferrule{\text{本部命題7・8の系と}\color{added}\text{組成への接続}}{\operatorname{BodyPart}(p_a,b)\quad\operatorname{obj}(i_a)=\mathrm{ex}(p_a)}{\operatorname{ProperIdeaPart}(i_a,j)}\\[.6em]
 \inferrule{\text{表象標識を取り出す}}{i_a=i_c\quad\operatorname{Inj}(p)}{a=c}\end{gathered}''',
'ThroughIIConstitution.II15','Ethica/Closed/ConstitutivePerception.lean')

edit('II','命題16の系1','II.16c1',
r'''\begin{aligned}
 \Gamma(h,g)\to\exists b,f\,[&\mathrm{Direct}(h,b)\land\mathrm{Inj}(f)\land
 \forall a\, (f_a\ne b\land\exists o,i\,[\mathrm{RepOcc}(i,b,o)\\
 &{}\land E(\mu(i))\land\mathrm{Perceived}(h,i)\land\mathrm{Inv}(i,b)\land\mathrm{Inv}(i,f_a)])].
 \end{aligned}''',
r'$f$ は外部物体を指定する有限添字上の列。要請3の多様な作用を別々の物体に対応させることは追加前提である。観念が両方の本性を含むことは、命題16と当の変状を知覚する命題12で得る。',
r'''\begin{gathered}
 \inferrule{\text{命題13・要請3と}\color{added}\text{外部の原因の多様性}}
 {\Gamma(h,g)}{\mathrm{Direct}(h,b)\quad\mathrm{Inj}(f)\quad\forall a\,\mathrm{Joint}(b,f_a,o_a)}\\[.7em]
 \inferrule{\text{命題12・16から同じ変状観念を取る}}
 {\mathrm{Joint}(b,f_a,o_a)}{\exists i\,[\mathrm{Perceived}(h,i)\land\mathrm{Inv}(i,b)\land\mathrm{Inv}(i,f_a)]}
 \end{gathered}''',
'ThroughIIConstitution.II16c1','Ethica/Closed/AffectionPerception.lean')

edit('II','命題17','II.17',
r'''\begin{aligned}
 \Gamma(h,g)\land\mathrm{Direct}(h,b)\land\mathrm{Body}(e)\to
 &\forall o,t\,[(\mathrm{Aff}(b,e,o,t)\land\neg\mathrm{Block}(h,e,t))\to\exists i\,[\mathrm{RepOcc}(i,b,o)\\
 &{}\land E(\mu(i))\land\mathrm{Perceived}(h,i)\land\mathrm{Presents}(h,e,i,t)]].
 \end{aligned}''',
r'変状が続き、外部物体の現前を排除するものがない各時点 $t$ についていう。現前するものとして考えることと外部物体が現に存在することは別であり、同じ観念を最後まで使う。',
r'''\begin{gathered}
 \inferrule{\text{命題12・16と}\color{added}\text{変状と共同作用の接続}}
 {\mathrm{Aff}(b,e,o,t)}{\exists i\,[\mathrm{RepOcc}(i,b,o)\land E(\mu(i))\land\mathrm{Perceived}(h,i)\land\mathrm{Inv}(i,e)]}\\[.7em]
 \inferrule{\color{added}\text{現前像に移す条件}}
 {\mathrm{Inv}(i,e)\quad\mathrm{Perceived}(h,i)\quad\neg\mathrm{Block}(h,e,t)}
 {\mathrm{Presents}(h,e,i,t)}
 \end{gathered}''',
'ThroughIIConstitution.II17','Ethica/Closed/AffectionPerception.lean')

edit('II','命題17の系','II.17c',
r'''\begin{aligned}
 \Gamma_{\mathrm{Trace}}(h,g,b,e,p,q,o_1,o_2)\to
 &\forall t\,[\mathrm{Replay}(b,e,t)\land\neg\mathrm{Block}(h,e,t)\land\neg E_t(e)\to\\
 &\neg E_t(e)\land\mathrm{Imagines}(h,e,t)].
 \end{aligned}''',
r'$\Gamma_{\mathrm{Trace}}$ は直接対象の身体、流動部分と軟らかい部分、二場面の反射等を指定する。物体の不在そのものは前提であり、不在と身体変状由来の現前像が両立する。',
r'''\begin{gathered}
 \inferrule{\text{要請5・身体論の公理2と}\color{added}\text{再生で同種の変状を得る}}
 {\Gamma_{\mathrm{Trace}}\quad\mathrm{Replay}(b,e,t)}{\exists o\,\mathrm{Aff}(b,e,o,t)}\\[.7em]
 \inferrule{\text{命題17・存在導入}}{\mathrm{Aff}(b,e,o,t)\quad\neg\mathrm{Block}(h,e,t)}{\mathrm{Imagines}(h,e,t)}
 \end{gathered}''',
'ThroughIIConstitution.II17cTrace','Ethica/Closed/AffectionPerception.lean')

edit('II','命題18','II.18',
r'''\begin{aligned}
 \Gamma(h,g)\land\mathrm{Direct}(h,b)\land\mathrm{Replay}(b,e,t)\to\forall d\,[(&\mathrm{Body}(d)\land d\ne e
 \land\mathrm{LearnedTogether}(b,e,d)\\
 &{}\land\neg\mathrm{Block}(h,d,t))\to\mathrm{Recall}(h,d,t)].
 \end{aligned}''',
r'手がかりの痕跡が再生された時点 $t$ に、共に変状を起こした各物体 $d$ を想起する経路である。任意の理由で手がかりを想像した場合や、相手の現前像が遮られる場合については示さない。',
r'''\begin{gathered}
 \inferrule{\color{added}\text{同時の変状と連想}}
 {\mathrm{Replay}(b,e,t)\quad\mathrm{LearnedTogether}(b,e,d)}{\exists o\,\mathrm{Aff}(b,d,o,t)}\\[.7em]
 \inferrule{\text{命題17と}\color{added}\text{連想による像は想起となる}}
 {\mathrm{Aff}(b,d,o,t)\quad\neg\mathrm{Block}(h,d,t)}{\mathrm{Recall}(h,d,t)}
 \end{gathered}''',
'ThroughIIConstitution.II18','Ethica/Closed/AffectionPerception.lean')

edit('II','命題19','II.19',
r'''\begin{aligned}
 \Gamma(h,g)\to\exists b,j\,[&\mathrm{Body}(b)\land\mathrm{Direct}(h,b)\land\mathrm{Primary}(j,h)
 \land\mathrm{obj}(j)=\mathrm{ex}(b)\\
 &{}\land\neg\mathrm{QuaMind}(j,h)\land\neg\mathrm{DirectKnowBody}(h,b)\\
 &{}\land(\mathrm{KnowsOwnBody}(h,b)\to\exists i\,\mathrm{Evidence}(h,b,i))].
 \end{aligned}''',
r'人体の主観念は当の精神の認識に帰属する仕方で神にあるのではない、と身体を更新する因果関係から示す。直接経路の排除と、変状を介する経路への限定は別であり、後者には経路を尽くす補完が要る。変状に基づく肯定側の経路も別途検証している。',
r'''\begin{gathered}
 \inferrule{\text{命題13・要請4・命題7と}\color{added}\text{更新者の因果と認識の資格}}
 {\mathrm{Direct}(h,b)\quad\mathrm{Primary}(j,h)\quad\mathrm{Renews}(p,b)}{\neg\mathrm{QuaMind}(j,h)}\\[.7em]
 \inferrule{\text{命題11の系と}\color{added}\text{直接経路の条件}}
 {\neg\mathrm{QuaMind}(j,h)}{\neg\mathrm{DirectKnowBody}(h,b)}\\[.7em]
 \inferrule{\color{added}\text{認識経路を尽くす条件}}
 {\mathrm{KnowsOwnBody}(h,b)\quad\neg\mathrm{DirectKnowBody}(h,b)}{\exists i\,\mathrm{Evidence}(h,b,i)}
 \end{gathered}''',
'ThroughIIConstitution.II19','Ethica/Closed/AffectionPerception.lean')

edit('II','命題20','II.20',
r'''\begin{aligned}
 \Gamma(h,g)\to\exists b,j,i,a\,[&\mathrm{Direct}(h,b)\land\mathrm{Primary}(j,h)
 \land\mathrm{obj}(j)=\mathrm{ex}(b)\\
 &{}\land\mathrm{obj}(i)=\mathrm{ex}(\mu(j))\land E(\mu(i))\land I_G(g,\mu(i))\land\mathrm{Thought}(a)\\
 &{}\land\mathrm{Expl}(g,A(a),\mu(j))\land\mathrm{Expl}(g,A(a),\mu(i))\\
 &{}\land\exists p\,C(\mu(p),\mathrm{ex}(\mu(i)))].
 \end{aligned}''',
r'同じ身体の主観念 $j$ を対象とする観念 $i$ が、同じ神のうちにある。その二つの形式的存在を同じ思惟属性で説明し、反省する観念には個別の近接原因もある。二つの因果系列が一対一に対応することまでは示さない。',
r'''\begin{gathered}
 \inferrule{\text{命題1・3・13と}\color{added}\text{包括観念から反省候補への射影}}
 {\Gamma(h,g)}{\mathrm{Primary}(j,h)\quad\mathrm{obj}(i)=\mathrm{ex}(\mu(j))\quad E(\mu(i))}\\[.7em]
 \inferrule{\text{第一部命題14の系1・15、本部命題6・9}}
 {\text{反省観念の形式的存在}}{I_G(g,\mu(i))\quad\exists p\,C(\mu(p),\mathrm{ex}(\mu(i)))}
 \end{gathered}''',
'ThroughIIConstitution.II20','Ethica/Closed/ReflexiveThought.lean')

edit('II','命題21','II.21',
r'''\begin{aligned}
 \Gamma(h,g)\to\exists b,j,i\,[&\mathrm{Direct}(h,b)\land\mathrm{Primary}(j,h)
 \land\mathrm{obj}(j)=\mathrm{ex}(b)\land\mathrm{Union}(j,b)\\
 &{}\land\mathrm{obj}(i)=\mathrm{ex}(\mu(j))\land E(\mu(i))\land I_G(g,\mu(i))
 \land\mathrm{Union}(i,\mu(j))].
 \end{aligned}''',
r'第一段で身体と主観念の結合を得て、その同じ主観念を対象とする反省観念へ、同種の結びつきを移す。二種類の結合が同じ関係を満たすという結論で、二つの観念が同じ個体だという結論ではない。',
r'''\begin{gathered}
 \inferrule{\text{命題12・13と}\color{added}\text{知覚・対象から結合への接続}}
 {\Gamma(h,g)}{\mathrm{Union}(j,b)}\\[.7em]
 \inferrule{\text{命題20と}\color{added}\text{同種の結合を反省へ移す}}
 {\mathrm{Union}(j,b)\quad\mathrm{obj}(i)=\mathrm{ex}(\mu(j))\quad E(\mu(i))}{\mathrm{Union}(i,\mu(j))}
 \end{gathered}''',
'ThroughIIConstitution.II21','Ethica/Closed/ReflexiveThought.lean')

edit('II','命題22','II.22',
r'''\begin{aligned}
 \Gamma(h,g)\to\exists b\,[&\mathrm{Direct}(h,b)\land\forall o\,(\mathrm{Occurs}(b,o)\to\exists i,k\,[\mathrm{RepOcc}(i,b,o)\\
 &{}\land\mathrm{Fin}(\mu(i))\land\mathrm{Perceived}(h,i)
 \land\mathrm{obj}(k)=\mathrm{ex}(\mu(i))\\
 &{}\land\mathrm{Fin}(\mu(k))\land I_G(g,\mu(k))\land\mathrm{QuaMind}(k,h)\\ &{}\land\mathrm{Perceived}(h,k)\land\mathrm{SameThought}(g,i,k)])].
 \end{aligned}''',
r'変状の観念 $i$ を知覚するだけでなく、それ自体を対象とする観念 $k$ も同じ精神が知覚する。$k$ の存在は、現実の有限な対象を表象する観念があるという共通条件を、$i$ の形式的様態に適用して導く。同じ精神への帰属には別の補完が要る。$\mathrm{SameThought}$ は、ある同じ思惟属性のもとで両観念の形式的存在が説明されることをいう。',
r'''\begin{gathered}
 \inferrule{\text{命題12・13}}{\mathrm{Occurs}(b,o)}{\mathrm{RepOcc}(i,b,o)\quad\mathrm{Fin}(\mu(i))\quad\mathrm{QuaMind}(i,h)}\\[.7em]
 \inferrule{\text{命題9の有限観念・}\color{added}\text{現実の対象の表象被覆}}
 {\mathrm{Fin}(\mu(i))}{\exists k\,[\mathrm{obj}(k)=\mathrm{ex}(\mu(i))\land\mathrm{Fin}(\mu(k))]}\\[.7em]
 \inferrule{\text{命題1・6}}{\mathrm{Fin}(\mu(i))\quad\mathrm{Fin}(\mu(k))}{\mathrm{SameThought}(g,i,k)}\\[.7em]
 \inferrule{\text{命題21・11の系と}\color{added}\text{反省観念の帰属}}
 {\mathrm{QuaMind}(i,h)\quad \mathrm{obj}(k)=\mathrm{ex}(\mu(i))}{\mathrm{QuaMind}(k,h)\land\mathrm{Perceived}(h,k)}
 \end{gathered}''',
'ThroughIIConstitution.II22','Ethica/Closed/ReflectivePerception.lean')

edit('II','命題23','II.23',
r'''\begin{aligned}
 \Gamma(h,g)\to\exists b\,[&\mathrm{Direct}(h,b)\land\neg\mathrm{DirectKnowSelf}(h)\\
 &{}\land(\mathrm{KnowSelf}(h)\to\exists o,i\,[\mathrm{Occurs}(b,o)\land\mathrm{RepOcc}(i,b,o)\land\mathrm{Perceived}(h,i)])\\
 &{}\land\forall e,o\,[(\mathrm{Joint}(b,e,o)\land\mathrm{Occurs}(b,o))\to\mathrm{KnowSelf}(h)]].
 \end{aligned}''',
r'命題19の直接的な身体認識の否定と、命題20の有限な生起様式を認めても、直接的な自己認識が同じ資格で否定されるとは限らない。命題16・22が与える変状の内容とその反省の知覚から、当の自己の本性もその反省に現れることへの移行も、別に示す必要がある。 現行証明は帰属の対応と経路の網羅性を明示している。',
r'''\begin{gathered}
 \inferrule{\text{命題19と}\color{added}\text{自己の直接認識と身体の直接認識の対応}}
 {\neg\mathrm{DirectKnowBody}(h,b)}{\neg\mathrm{DirectKnowSelf}(h)}\\[.7em]
 \inferrule{\color{added}\text{自己認識の経路を尽くす}}
 {\mathrm{KnowSelf}(h)\quad\neg\mathrm{DirectKnowSelf}(h)}{\exists o,i\,[\mathrm{RepOcc}(i,b,o)\land\mathrm{Perceived}(h,i)]}\\[.7em]
 \inferrule{\text{命題16・22と}\color{added}\text{当の変状の反省を自己認識とする}}
 {\mathrm{Joint}(b,e,o)\quad\mathrm{Occurs}(b,o)}{\mathrm{KnowSelf}(h)}
 \end{gathered}''',
'ThroughIIConstitution.II23','Ethica/Closed/ReflectivePerception.lean')

edit('II','命題24','II.24',
r'''\begin{aligned}
 \Gamma(h,g)\to\exists b,j\,[&\mathrm{Direct}(h,b)\land\mathrm{Primary}(j,h)
  \land\mathrm{obj}(j)=\mathrm{ex}(b)\\
 &{}\land\forall p\,[\mathrm{BodyPart}(p,b)\to\exists c\,(\mathrm{Required}(p,c)\land\neg\mathrm{Available}(j,c))]].
 \end{aligned}''',
r'身体の部分の構成が保たれる交替と、命題9・7に沿う別個の先行原因を保っても、その原因が人体の主観念に利用できないことは従わない。原文の「人体の観念だけ」がその履歴を初めから排除する読みでは、この局所例は適用されない。 現行証明は履歴が主観念のうちに利用できないことを明示する。',
r'''\begin{gathered}
 \inferrule{\text{補助定理4と}\color{added}\text{小部分の交換例}}{\mathrm{BodyPart}(p,b)}{\text{同じ構成を保つ交換}}\\[.7em]
 \inferrule{\text{命題3・9・13と}\color{added}\text{全体の観念に欠ける部分の要因}}
 {\mathrm{Primary}(j,h)\quad\text{同じ構成を保つ交換と部分観念への原因}}
 {\exists c\,[\mathrm{Required}(p,c)\land\neg\mathrm{Available}(j,c)]}
 \end{gathered}''',
'ThroughIIConstitution.II24','Ethica/Closed/ReflectivePerception.lean')

edit('II','命題25','II.25',
r'''\begin{aligned}
 \mathrm{Joint}(b,e,o)\land\mathrm{RepOcc}(i,b,o)\to{}&
 \mathrm{Inv}(i,e)\land(\exists c\,[\mathrm{Required}(e,c)\land\neg\mathrm{Available}(i,c)])\\
 &{}\land\neg\mathrm{AdequatelyExplains}(i,e).
 \end{aligned}''',
r'外物の本性が変状観念に現れ、その外物自体には別の先行原因があるとしても、その原因まで同じ変状観念に現れないとは限らない。現行証明は、必要な要因の少なくとも一つが当の観念にはないという補完を用いる。',
r'''\begin{gathered}
 \inferrule{\text{命題16}}{\mathrm{Joint}(b,e,o)\quad\mathrm{RepOcc}(i,b,o)}{\mathrm{Inv}(i,e)}\\[.7em]
 \inferrule{\text{命題9と}\color{added}\text{外物の独立した履歴}}
 {\mathrm{Inv}(i,e)\quad\text{外物そのものを表す観念の先行因}}
 {\exists c\,[\mathrm{Required}(e,c)\land\neg\mathrm{Available}(i,c)]}\\[.7em]
 \inferrule{\text{定義・否定導入}}
 {\exists c\,[\mathrm{Required}(e,c)\land\neg\mathrm{Available}(i,c)]}
 {\neg\mathrm{AdequatelyExplains}(i,e)}
 \end{gathered}''',
'ThroughIIConstitution.II25ForAnyPercept','Ethica/Closed/ReflectivePerception.lean')

edit('II','命題26','II.26',
r'''\begin{aligned}
 \Gamma(h,g)\to\exists b\,[&\mathrm{Direct}(h,b)\land\forall e,i,t\,[(e\ne b\land\mathrm{Perceived}(h,i)
 \land\mathrm{AsActual}(h,e,i,t))\to\\
 &\exists s,o\,(s\preceq t\land E_s(e)\land\mathrm{Aff}(b,e,o,s)\land\mathrm{RepOcc}(i,b,o))]].
 \end{aligned}''',
r'命題7で因果の順序と観念の連結を一致させても、外物を現実にあるものとして知覚する経路が当の身体の変状に限られるとは従わない。身体が当の外物から一度も変状を受けない局所例でも、別の観念による提示は成り立つ。身体の変状がある場合の肯定方向とは別の不足である。 再構成の履歴では、変状時点は提示時点以前であり、外物の当座の現実存在は要求しない。',
r'''\begin{gathered}
 \inferrule{\color{added}\text{現前する外物と身体の観念の連結}}
 {\mathrm{AsActual}(h,e,i,t)\quad\mathrm{Direct}(h,b)}{\exists k\,[\mathrm{obj}(k)=\mathrm{ex}(e)\land L_I(k,j)]}\\[.7em]
 \inferrule{\text{命題7と}\color{added}\text{同じ観念の身体履歴}}
 {L_I(k,j)\quad\mathrm{obj}(j)=\mathrm{ex}(b)}{\exists s,o\,[s\preceq t\land E_s(e)\land\mathrm{Aff}(b,e,o,s)\land\mathrm{RepOcc}(i,b,o)]}
 \end{gathered}''',
'ThroughIIConstitution.II26','Ethica/Closed/FiniteEpistemicScope.lean')

edit('II','命題26の系','II.26c',
r'''\begin{aligned}
 \Gamma(h,g)\to\exists b\,[&\mathrm{Direct}(h,b)\land\forall e,i,t\,[(e\ne b\land\mathrm{Perceived}(h,i)
 \land\mathrm{Presents}(h,e,i,t))\to\\
 &(\exists c\,[\mathrm{Required}(e,c)\land\neg\mathrm{Available}(i,c)])\land\neg\mathrm{AdequatelyExplains}(i,e)]].
 \end{aligned}''',
'提示する当の観念を命題26で変状の履歴に結び直し、命題25をその同じ観念に適用する。当座に外物が実在することは不要であり、別の観念で外物を十全に知ることは排除しない。',
r'''\begin{gathered}
 \inferrule{\text{命題26と}\color{added}\text{現前像から現実のものとしての見立てへ}}
 {\mathrm{Presents}(h,e,i,t)\quad\mathrm{Perceived}(h,i)}{\exists s,o\,[\mathrm{Aff}(b,e,o,s)\land\mathrm{RepOcc}(i,b,o)]}\\[.7em]
 \inferrule{\text{同じ観念に対する命題25}}{\text{変状を表す }i}{\neg\mathrm{AdequatelyExplains}(i,e)}
 \end{gathered}''',
'ThroughIIConstitution.II26c','Ethica/Closed/FiniteEpistemicScope.lean')

edit('II','命題27','II.27',
r'''\begin{aligned}
 \mathrm{Joint}(b,e,o)\land\mathrm{RepOcc}(i,b,o)\to{}&
 \mathrm{Inv}(i,b)\land(\exists c\,[\mathrm{Required}(b,c)\land\neg\mathrm{Available}(i,c)])\\
 &{}\land\neg\mathrm{AdequatelyExplains}(i,b).
 \end{aligned}''',
'身体が別の仕方でも変状することから、その身体の説明に必要な要因が当の変状観念にないとは従わない。二つの異なる変状を保ち、選んだ一方の観念に身体自体の先行原因も含まれる場合を調べた。現行証明は、その原因が観念に含まれないことを補う。',
r'''\begin{gathered}
 \inferrule{\text{命題16}}{\mathrm{Joint}(b,e,o)\quad\mathrm{RepOcc}(i,b,o)}{\mathrm{Inv}(i,b)}\\[.7em]
 \inferrule{\text{命題9と}\color{added}\text{身体の別の状態の原因}}
 {\mathrm{Inv}(i,b)\quad\text{別の作用状態への先行因}}{\exists c\,[\mathrm{Required}(b,c)\land\neg\mathrm{Available}(i,c)]}
 \end{gathered}''',
'ThroughIIConstitution.II27','Ethica/Closed/FiniteEpistemicScope.lean')

edit('II','命題28','II.28',
r'''\begin{aligned}
 \Gamma(h,g)\to\exists b\,[&\mathrm{Direct}(h,b)\land\forall e,o,i\,[\bigl(\mathrm{Joint}(b,e,o)\land\mathrm{RepOcc}(i,b,o)\\
 &{}\land\mathrm{QuaMind}(i,h)\bigr)\to\\
 &\mathrm{NoPremise}(i,e)\land(\exists p\,\mathrm{BodyPart}(p,b)\land\mathrm{NoPremise}(i,p))\\
  &{}\land\neg\mathrm{ClearDistinct}(h,i)]].
 \end{aligned}''',
r'$\mathrm{NoPremise}(i,x)$ は、$i$ が $x$ についての結論を含みながら、その説明に必要な根拠を欠くことを表す。身体全体の主観念に部分の説明要因が欠けても、当の変状観念に同じ要因が欠けるとは限らない。ただし、明晰・判明さが外物についても説明の前提を欠かさないことを含むなら、命題25から原文の結論を得られる。限定された見分けやすさと、原因を尽くす明晰さを区別する。',
r'''\begin{gathered}
 \inferrule{\text{命題16・25と}\color{added}\text{本性の表象と結論の接続}}
 {\mathrm{RepOcc}(i,b,o)\quad\mathrm{Joint}(b,e,o)}{\mathrm{NoPremise}(i,e)}\\[.7em]
 \inferrule{\text{命題24・要請3と}\color{added}\text{部分の不足要因を変状観念へ移す}}
 {\text{全体の主観念に部分の要因がない}}{\exists p\,[\mathrm{BodyPart}(p,b)\land\mathrm{NoPremise}(i,p)]}\\[.7em]
 \inferrule{\color{added}\text{必要な前提が欠ければ明晰判明ではない}}
 {\mathrm{NoPremise}(i,e)\quad\mathrm{QuaMind}(i,h)}{\neg\mathrm{ClearDistinct}(h,i)}
 \end{gathered}''',
'ThroughIIConstitution.II28','Ethica/Closed/FiniteEpistemicScope.lean')

edit('II','命題29','II.29',
r'''\begin{aligned}
 \Gamma_{29}(h,b,e,o,i,j,k)\to\exists c\,[&\mathrm{Required}(b,c)\land\neg\mathrm{Available}(i,c)\\
 &\land\mathrm{Required}(\mu(j),c)\land\neg\mathrm{Available}(k,c)].
 \end{aligned}''',
r'$\Gamma_{29}$ は直接の身体、その主観念 $j$、共同作用と変状観念 $i$、そして $i$ を対象とする反省観念 $k$ を指定する。命題27に従って身体について一階の観念に欠ける要因があり、その要因が当の精神の説明にも必要だと認めても、二階の観念にも同じ要因が欠けるとは従わない。第一部公理6が定める真の観念と対象との一致は、二階で使える説明要因を制限しない。',
r'''\begin{gathered}
 \inferrule{\text{命題27}}{\Gamma_{29}}{\exists c\,[\mathrm{Required}(b,c)\land\neg\mathrm{Available}(i,c)]}\\[.7em]
 \inferrule{\color{added}\text{必要な要因とその取得経路を反省へ移す}}
 {\mathrm{Required}(b,c)\quad\neg\mathrm{Available}(i,c)\quad\mathrm{obj}(k)=\mathrm{ex}(\mu(i))}
 {\mathrm{Required}(\mu(j),c)\land\neg\mathrm{Available}(k,c)}
 \end{gathered}''',
'ThroughIIConstitution.II29','Ethica/Closed/FiniteEpistemicScope.lean')

edit('II','命題29の系','II.29c',
r'''\begin{aligned}
 \Gamma(h,g)\to\exists b,j\,[&\mathrm{Direct}(h,b)\land\mathrm{Primary}(j,h)\land
 \forall e,o\,[(\mathrm{Encounter}(b,e,o)\land\mathrm{Alone}(h,o))\to\\
 &\exists i,k\,[\mathrm{RepOcc}(i,b,o)\land\mathrm{Perceived}(h,i)
 \land\mathrm{obj}(k)=\mathrm{ex}(\mu(i))\land\mathrm{Perceived}(h,k)\\
 &{}\land\neg\mathrm{AdequatelyExplains}(i,e)\land\neg\mathrm{AdequatelyExplains}(i,b)\\
 &{}\land\neg\mathrm{AdequatelyExplains}(k,\mu(j))\land\neg\mathrm{ClearDistinct}(h,i)]]].
 \end{aligned}''',
'外から起こった一つの出会いを単独で考える場合の結果であり、知覚した変状とその反省観念の組を固定する。別々の認識を組み合わせた内的推論の十全性は、この系の結論に含まれない。',
r'''\begin{gathered}
 \inferrule{\text{命題13・22と}\color{added}\text{出会いは身体に生じた変状}}
 {\mathrm{Encounter}(b,e,o)\quad\mathrm{Direct}(h,b)}{\text{同じ変状観念 }i\text{ と反省観念 }k}\\[.7em]
 \inferrule{\text{命題25・27・28・29}}{\text{同じ組 }(i,k)\text{ への各命題の適用}}
 {\begin{gathered}\neg\mathrm{AdequatelyExplains}(i,e)\land\neg\mathrm{AdequatelyExplains}(i,b)\\
 \neg\mathrm{AdequatelyExplains}(k,\mu(j))\land\neg\mathrm{ClearDistinct}(h,i)\end{gathered}}
 \end{gathered}''',
'ThroughIIConstitution.II29c','Ethica/Closed/FiniteEpistemicScope.lean')

edit('II','命題30','II.30',
r'''\begin{aligned}
 \Gamma(h,g)\to\exists b\,[&\mathrm{Direct}(h,b)\land\forall w,o,i,l,r\,
 (\Gamma_{\mathrm{dur}}(h,b,w,o,i,l,r)\to\\
 &\exists c\,[\mathrm{DurNeed}(c,b)\land\mathrm{Required}(b,c)\land\neg\mathrm{Available}(i,c)])].
 \end{aligned}''',
r'$\Gamma_{\mathrm{dur}}$ は作動、持続、その持続についての観点と当の精神による知覚を指定する。第一部命題28による存在と作用の無限の因果系列があっても、自分の身体の持続に必要な要因が当の精神の観念に欠けるとは従わない。存在を生じさせるだけで持続の終端が決まるとはせず、身体の持続に関係する要因が当人に分かっている場合を調べた。',
r'''\begin{gathered}
 \inferrule{\text{命題13・第一部命題28}}{\Gamma(h,g)\quad\text{有限な身体の作動}}{\text{当の身体に至る先行因果系列}}\\[.7em]
 \inferrule{\text{命題11の系と}\color{added}\text{精神の範囲外の持続要因}}
 {\Gamma_{\mathrm{dur}}\quad\text{同じ系列}}{\exists c\,[\mathrm{Required}(b,c)\land\neg\mathrm{Available}(i,c)]}
 \end{gathered}''',
'ThroughIIConstitution.II30','Ethica/Closed/DurationKnowledge.lean')

edit('II','命題31','II.31',
r'''\begin{aligned}
 \Gamma_{31}\to{}&\neg\mathrm{IntrinsicEnd}(x)\land
  (\forall c\,[C(c,\mathrm{ex}(x))\to\neg\mathrm{ExistenceCauseFixesEnd}(c,x)])\\
 &{}\land\exists c\,[\mathrm{DurNeed}(c,x)\land\mathrm{Required}(x,c)\land\neg\mathrm{Available}(i,c)].
 \end{aligned}''',
r'$\Gamma_{31}$ は人間の精神、有限な対象 $x$、その作動と持続、当の精神が知覚する持続観念を指定する。命題30と同じ有限な因果系列の補題を使う。終端を説明する要因は、単に存在を生じさせる原因とは別である。 自分の身体と外の個物が同じ型の無限の因果系列に従うとしても、持続についての認識まで同じ水準になるとは限らない。自分の身体の持続に必要な要因は欠けるが、外の個物について必要な要因は得られる場合を、同じ精神・同じ観念で検査した。 同じ法則を対象に適用することと、当の対象の説明要因が得られるかどうかは別である。',
r'''\begin{gathered}
 \inferrule{\text{定義5とその説明}}{\mathrm{Duration}(x,l,r)}{\neg\mathrm{IntrinsicEnd}(x)\quad\text{存在原因は終端を決めない}}\\[.7em]
 \inferrule{\text{第一部命題28と}\color{added}\text{精神の範囲外の持続要因}}
 {\text{対象 }x\text{ に至る因果系列}}{\exists c\,[\mathrm{DurNeed}(c,x)\land\mathrm{Required}(x,c)\land\neg\mathrm{Available}(i,c)]}
 \end{gathered}''',
'ThroughIIConstitution.II31','Ethica/Closed/DurationKnowledge.lean')

edit('II','命題31の系','II.31c',
r'''\begin{aligned}
 \Gamma_{31}\to{}&\neg\mathrm{AdequatelyExplains}(i,x)\land\forall v\,
 [(\mathrm{Case}(v)\land\mathrm{SameOrder}(w,v))\to\\
 &{}[(E_w(x)\leftrightarrow E_v(x))\land\forall u\,(D_w(x,u)\leftrightarrow D_v(x,u))]].
 \end{aligned}''',
'持続についての説明不足が、ここでいう認識上の偶然性である。これとは別に、同じ神的秩序の事例間では存在と作動が一致する。別の事例で消滅することや、実際の未来の消滅を示したのではない。「破壊されうる」の作用因については第四部公理を、時と場所に限定されることについては第五部命題37備考を参照されたい。いずれも原文がこの証明で引用した箇所ではない。',
r'''\begin{gathered}
 \inferrule{\text{本部命題31}}{\Gamma_{31}}{\neg\mathrm{AdequatelyExplains}(i,x)}\\[.7em]
 \inferrule{\text{第一部命題29}}{\mathrm{SameOrder}(w,v)}{(E_w(x)\leftrightarrow E_v(x))\quad(D_w(x,u)\leftrightarrow D_v(x,u))}
 \end{gathered}''',
'ThroughIIConstitution.II31c','Ethica/Closed/DurationKnowledge.lean')

edit('II','命題32','II.32',
r'\mathrm{FullGod}(i)\to\mathrm{Agrees}(i,\mathrm{obj}(i))\land\mathrm{TrueIdea}(i).',
'神に完全な説明のもとで帰される観念が、当の対象と一致して真である。第一部公理6が直接与えるのは真から一致への向きであり、一致から真への移行をこの範囲で補う。',
r'''\begin{gathered}
 \inferrule{\text{命題7と}\color{added}\text{完全な因果対応}}
 {\mathrm{FullGod}(i)}{\mathrm{Agrees}(i,\mathrm{obj}(i))}\\[.7em]
 \inferrule{\color{added}\text{一致から真へ}}
 {\mathrm{Agrees}(i,\mathrm{obj}(i))\quad\mathrm{FullGod}(i)}{\mathrm{TrueIdea}(i)}
 \end{gathered}''',
'ThroughIIConstitution.II32','Ethica/Closed/TruthAndError.lean')

edit('II','命題33','II.33',
r'\neg\exists x,i\,\mathrm{PositiveErrorForm}(x,i).',
'肯定的な誤りの形を成すものと、限定された観点で誤って判断することを区別する。前者が実在するなら神のうちにあり、完全な範囲で対象に一致することと、誤りの形として対象に一致しないことが矛盾する。 第一部命題15により、想定した積極的な思惟様態は神の外に置けない。命題32を認め、その様態が「神に即してもその同じ観念を誤りにする」という意味で誤りの形をなすと読むと、真と偽が両立しない。誤った判断にも積極的な担い手があることは否定しない。 現行のLean再構成は真理を経由せず、積極的な誤りの形と対象との一致を両立させない、別の経路を用いる。',
r'\inferrule{\text{第一部命題15・本部命題32と}\color{added}\text{誤り候補の完全範囲への移送}}{[\mathrm{PositiveErrorForm}(x,i)]^1}{\bot}',
'ThroughIIConstitution.II33','Ethica/Closed/TruthAndError.lean')

edit('II','命題34','II.34',
r'\Gamma_{34}(h,i)\land\mathrm{AdequateIdea}(i)\land\mathrm{AdequateInMind}(i,h)\to\mathrm{TrueIdea}(i).',
r'$\Gamma_{34}$ は現実の人間が観念 $i$ を知覚すること。観念の十全性には当の精神における十全性を区別し、神に帰される完全な範囲へ移して命題32を使う。 命題11の系で当の観念を同じ精神を構成するかぎりでの神のうちに置き、その同じ観念が十全だという条件を保って命題32を適用する。ここでは命題32を成立するものとして受け取り、命題32自身の証明の不足は重ねて数えない。 現行のLeanの命題32の入力は神に「完全な仕方で」関係することに絞ってある。その定式化では、同じ観念がこの資格を満たすことを別に登録している。',
r'\inferrule{\text{命題11の系・命題32と}\color{added}\text{完全範囲への移送}}{\mathrm{Perceived}(h,i)\quad\mathrm{AdequateIdea}(i)\quad\mathrm{AdequateInMind}(i,h)}{\mathrm{TrueIdea}(i)}',
'ThroughIIConstitution.II34','Ethica/Closed/TruthAndError.lean')

edit('II','命題35','II.35',
r'\mathrm{FalseJudgment}(i,h)\to\neg\mathrm{TotalIgnorance}(i,h)\land\mathrm{IncompleteJudgment}(i,h).',
'誤って判断することは何も知らないこととは異なり、当の観念をもちながら必要な訂正観念を欠く。逆に、ある観念を欠くだけで必ず誤りになるとは言わない。 誤った当の判断に訂正理由が使われないことと、当人がそれを利用できないことは別である。前者を欠如と読むなら、当人がすでに持つ訂正理由に従わない場合も含まれる。可用性の不足だけに限る再構成の取りこぼしとして記し、原文の主命題の不足には数えない。',
r'\inferrule{\text{命題33と}\color{added}\text{偽の判断の三分と単なる無知の排除}}{\mathrm{FalseJudgment}(i,h)}{\neg\mathrm{TotalIgnorance}(i,h)\quad\mathrm{IncompleteJudgment}(i,h)}',
'ThroughIIConstitution.II35','Ethica/Closed/TruthAndError.lean')

edit('II','命題36','II.36',
r'''\begin{aligned}
 \Gamma_{36}\to{}& I_G(g,\mu(i))\land I_G(g,\mu(j))\land\mathrm{SameThought}(g,i,j)\\
 &{}\land\forall k\,[(k=i\lor k=j)\to\mathrm{Invariant}(\mu(k),w,v)]\\
 &{}\land\mathrm{ParticularView}(i,h)\land\mathrm{TrueIdea}(j).
 \end{aligned}''',
r'$\Gamma_{36}$ は限定された偽の判断を担う現実の観念 $i$、完全な判断に用いる現実の観念 $j$、同じ神的秩序の二つの事例を指定する。同じ法則に従うことを示すのであって、両者が一つ一つ同じ原因から生じるとは言わない。 同じ必然性を、同じ神的秩序において同じ原因法則が両方の観念の様態に適用されることと読む。第一部命題29から実在するどちらの様態にも同じ不変性が出る。二つの様態が同じ個別原因から生まれるという意味ではない。',
r'''\begin{gathered}
 \inferrule{\text{第一部命題15・29、本部命題1・6}}
 {\text{二つの観念の現実の形式的様態}}{I_G(g,\mu(i))\quad I_G(g,\mu(j))\quad\mathrm{SameThought}(g,i,j)}\\[.7em]
 \inferrule{\text{命題32と}\color{added}\text{完全な範囲の判断}}
 {\mathrm{FalseJudgment}(i,h)\quad\text{完全範囲にある }j}
 {\mathrm{ParticularView}(i,h)\land\mathrm{TrueIdea}(j)}
 \end{gathered}''',
'ThroughIIConstitution.II36','Ethica/Closed/TruthAndError.lean')

edit('II','命題37','II.37',
r'''\begin{aligned}
 \mathrm{Common}(S,a)\land [\forall x\in S\,\mathrm{Separable}_S(x)]
  \to \forall x\in S\,\neg\mathrm{Ess}_{\leftrightarrow}(a,x).
 \end{aligned}''',
r'共通性の対象範囲を $S$ とする。$\mathrm{Separable}_S(x)$ は $x$ を把握しなくとも別の成員を把握できる許容事例があること。多くの物体が特徴を共有するという観察事実だけでは、把握可能性の分離は出ない。',
r'\inferrule{\text{定義2・背理法}}{\text{別の成員 }y\text{ を把握する}\quad\mathrm{Common}(S,a)\quad[\mathrm{Ess}_{\leftrightarrow}(a,x)]^1}{\text{把握できないはずの }x\text{ を把握する}}',
'ThroughIIConstitution.II37','Ethica/Closed/CommonUnderstanding.lean')

edit('II','命題38','II.38',
r'''\begin{aligned}
 G(g)\to\exists a\,[&\mathrm{Common}(\mathrm{Body},a)\land\forall h\,
 [(\mathrm{Human}(h)\land E(h))\to\\
 & (\exists k\,[\mathrm{FeatureIdea}(k,a)\land\mathrm{Perceived}(h,k)\land\mathrm{Adeq}(k)])\\
 & {}\land\forall q\,[(\mathrm{AsCommon}(h,a,q)\land\mathrm{Perceived}(h,q))\to\mathrm{Adeq}(q)]]].
 \end{aligned}''',
'共通の性質として把握する場合を対象とする。身体論から共通の性質を選び、変状から共通概念を取り出す補題を用いて十全な観念を得る。それと同じ共通性を把握する別の観念では、同じ内在的標識が保たれると補う。数的に一つの観念を全員が共有するとは言わない。任意の共通性質についても、その性質を介する変状への接近があるなら、同じ議論が成り立つ。 全物体に共通し神のうちで十全に表される性質でも、それが当の精神にも十全に与えられるとは限らない。変状観念が当の性質を指し示すことと、その性質だけを切り出した十全な観念に当人が接近できることを分けた。',
r'''\begin{gathered}
 \inferrule{\text{身体論の補助定理2・共通性の接続}}{G(g)}{\mathrm{Common}(\mathrm{Body},a)}\\[.7em]
 \inferrule{\text{共通概念の補題と}\color{added}\text{共通性としての把握は標識を保つ}}
 {\mathrm{Common}(\mathrm{Body},a)\quad\mathrm{AsCommon}(h,a,q)}{\mathrm{Adeq}(q)}
 \end{gathered}''',
'ThroughIIConstitution.II38','Ethica/Closed/CommonUnderstanding.lean')

edit('II','命題38の系','II.38c',
r''' G(g)\to\exists a\,\forall h\,[(\mathrm{Human}(h)\land E(h))\to\exists k\,
 [\mathrm{FeatureIdea}(k,a)\land\mathrm{Perceived}(h,k)\land\mathrm{Adeq}(k)]]. ''',
'任意の人間の精神について、同じ性質を表す十全な共通概念を得る。それを表す観念は精神ごとに取り出す。',
r'\inferrule{\text{命題38・連言除去}}{\text{あらゆる身体に共通する性質とその把握}}{\forall h\,\exists k\,\mathrm{FeatureIdea}(k,a)\quad\text{（現実の人間について）}}',
'ThroughIIConstitution.II38c','Ethica/Closed/CommonUnderstanding.lean')

edit('II','命題39','II.39',
r'''\begin{aligned}
 \Gamma_{39}\to\exists i,k\,[&\mathrm{RepOcc}(i,b,o)\land\mathrm{Perceived}(h,i)\\
 &{}\land\mathrm{FeatureIdea}(k,a)\land\mathrm{Perceived}(h,k)\land\mathrm{Adeq}(k)].
 \end{aligned}''',
r'$\Gamma_{39}$ は精神の当の身体、外物と共通する性質 $a$、当の性質を介する共同作用を指定する。変状全体の観念 $i$ ではなく、共通の性質について取り出した観念 $k$ を十全とする。同じ変状からでも外物そのものの説明はなお不足しうる。 特定の物体群だけに共通する性質を実際に介して変状が起き、その性質が当の観念に現れても、完全な標識を保つ性質観念が同じ精神にあるとは限らない。共通性をただ列挙するだけの例ではなく、当の作用に使われる場合を検査した。',
r'''\begin{gathered}
 \inferrule{\text{命題12・13・16}}{\Gamma_{39}}{\mathrm{Perceived}(h,i)\quad\mathrm{Inv}(i,b)\quad\mathrm{Inv}(i,e)}\\[.7em]
 \inferrule{\text{定義4と}\color{added}\text{共通部分の標識保存と射影}}
 {\text{性質 }a\text{ を介する共同作用と変状観念 }i}
 {\mathrm{FeatureIdea}(k,a)\land\mathrm{Perceived}(h,k)\land\mathrm{Adeq}(k)}
 \end{gathered}''',
'ThroughIIConstitution.II39','Ethica/Closed/CommonUnderstanding.lean')

edit('II','命題39の系','II.39c',
r'\Gamma_{39c}\land\#\{a:\mathrm{AccessibleCommon}(h,b,a)\}\ge n\to\#\{i:\mathrm{Perceived}(h,i)\land\mathrm{Adeq}(i)\}\ge n.',
r'$\#S\ge n$ は相異なる $n$ 個の元があるという有限下限の表記。当の身体が実際にその性質を通じて変状する事例を各性質について取り、命題39で十全な観念を得る。相異なる性質から得た観念を別々に数えるには、一つの観念が異なる二つの性質に対応しないという条件が要る。この有限下限は、原文の「いっそう適する」を測る心理的尺度ではない。',
r'\inferrule{\text{命題39と}\color{added}\text{性質の同定}}{\text{相異なる }n\text{ 個の利用可能な性質}}{\text{相異なる }n\text{ 個の十全な共通概念}}',
'ThroughIIConstitution.II39c','Ethica/Closed/CommonUnderstanding.lean')

edit('II','命題40','II.40',
r'''\begin{aligned}
 \mathrm{Human}(h)\land E(h)\land\mathrm{Follows}(h,P,q)&\land
  [\forall p\in P\,(\mathrm{Perceived}(h,p)\land\mathrm{Adeq}(p))]\\
   &\to \mathrm{Perceived}(h,q)\land\mathrm{Adeq}(q).
 \end{aligned}''',
'実際の導出がその精神の範囲で行われることと、定義4の内在的標識を導出が保つことを分ける。各前提が十全でなくても、必要な各標識がどれかの前提に備わり、導出がそれを保つと別途仮定すれば結論の十全性を示せる。それはこの命題の無条件の一般化ではない。 同じ精神にある十全な観念が因果的に先行するだけでは、後続観念も十全だとは言えない。原文後半のように、その精神を構成する資格だけで結論の全体が説明されるという強い意味で導出を読むなら、単なる因果辺の例は適用されない。',
r'''\begin{gathered}
 \inferrule{\text{命題11の系と}\color{added}\text{導出の範囲}}
 {\forall p\in P\,\mathrm{Perceived}(h,p)\quad\mathrm{Follows}(h,P,q)}{\mathrm{QuaMind}(q,h)}\\[.7em]
 \inferrule{\text{定義4と}\color{added}\text{導出は内在的標識を保つ}}
 {\forall p\in P\,\mathrm{Adeq}(p)\quad\text{当の範囲内の導出}}{\mathrm{Adeq}(q)}
 \end{gathered}''',
'ThroughIIConstitution.II40','Ethica/Closed/CommonUnderstanding.lean')

edit('II','命題41','II.41',
r'''\begin{aligned}
 \mathrm{Human}(h)\land E(h)\to\forall i\,[&
 (\mathrm{FalseJudgment}(i,h)\to K_1(h,i))\\
 &{}\land((K_2(h,i)\lor K_3(h,i))\to\mathrm{TrueIdea}(i))].
 \end{aligned}''',
'偽の判断については命題35から不足を求め、その由来を第一種に限定する。第二・第三種からは、その精神における十全性を補って命題34で真とする。第一種であれば必ず偽だとは言わない。 認識の分類と命題34・35を認めれば、偽の判断を第一種に限定し、第二・第三種を真とできる。第一種に属する認識がすべて偽であるという逆は含まれない。',
r'''\begin{gathered}
 \inferrule{\text{命題35と}\color{added}\text{偽判断の由来}}{\mathrm{FalseJudgment}(i,h)}{K_1(h,i)}\\[.7em]
 \inferrule{\text{命題34と}\color{added}\text{第二・第三種の十全性}}
 {K_2(h,i)\lor K_3(h,i)}{\mathrm{TrueIdea}(i)}
 \end{gathered}''',
'ThroughIIConstitution.II41','Ethica/Closed/RationalCertainty.lean')

edit('II','命題42','II.42',
r'''\begin{aligned}
 \mathrm{Discrim}(h,i)&\to\mathrm{Adeq}(i)\land(K_2(h,i)\lor K_3(h,i)),\\
 K_1(h,i)\land\neg(K_2(h,i)\lor K_3(h,i))&\to\neg\mathrm{Discrim}(h,i).
 \end{aligned}''',
'真偽を区別する根拠には十全性と第二種または第三種の認識が要る。第一種だけでは十分でない。任意の命題の真偽を決定する能力や、第一種の契機が同時にあれば失敗するという主張ではない。 原文の推論は、真偽の区別に第二・第三種が必要であることを示す。任意の事柄について何かを十全に知れば真偽を区別できるという逆は出ない。ただし「真と偽についての十全な観念」が区別の仕方を含む読みは残る。',
r'\inferrule{\color{added}\text{区別に必要な十全性と由来}}{\mathrm{Discrim}(h,i)}{\mathrm{Adeq}(i)\land(K_2(h,i)\lor K_3(h,i))}',
'ThroughIIConstitution.II42','Ethica/Closed/RationalCertainty.lean')

edit('II','命題43','II.43',
r'''\begin{aligned}
 \Gamma_{43}(h,g,i)\to{}&\mathrm{Certain}(h,i)\land\exists k\,[\mathrm{obj}(k)=\mathrm{ex}(\mu(i))\\
 &{}\land I_G(g,\mu(k))\land\mathrm{Perceived}(h,k)\land\mathrm{Adeq}(k)\land\mathrm{TrueIdea}(k)].
 \end{aligned}''',
r'$\Gamma_{43}$ は、その精神に実際にある真なる観念 $i$ を、その有限な形式的存在とともに指定する。反省観念の存在と、それが当の精神に十全に帰属することを分ける。後者と、そこから確信が生じることを補う。',
r'''\begin{gathered}
 \inferrule{\text{命題22で使った有限な観念の反省}}{\mathrm{Finite}(\mu(i))}{\exists k\,\mathrm{obj}(k)=\mathrm{ex}(\mu(i))}\\[.7em]
 \inferrule{\text{命題11の系・命題34と}\color{added}\text{十全な反省の帰属}}
 {\text{同じ精神にある }i\quad\text{それについての反省 }k}{\mathrm{Adeq}(k)\land\mathrm{TrueIdea}(k)}\\[.7em]
 \inferrule{\color{added}\text{同じ観念の真なる反省が確信を与える}}{\mathrm{TrueIdea}(k)\quad\mathrm{Perceived}(h,k)}{\mathrm{Certain}(h,i)}
 \end{gathered}''',
'ThroughIIConstitution.II43','Ethica/Closed/RationalCertainty.lean')

edit('II','命題44','II.44',
r'''\begin{aligned}
 \Gamma_{44}(h,x,i)\land K_2(h,i)\to \mathrm{TrueIdea}(i)\land
 \mathrm{Agrees}(i,\mathrm{ex}(x))\land\mathrm{AsNecessary}(h,i).
 \end{aligned}''',
'第二種認識は命題41で真であり、第一部公理6で対象に一致する。第一部命題29によって、対象の存在は同じ神的秩序の事例間で一致する。この一致を必然性として捉えるところを補完する。 対象を真に捉え、対象の存在が同じ秩序で変わらないとしても、その観念が存在を必然なものとして明示的に捉えるとは限らない。「あること」と「必然だと捉えること」を分ける。',
r'''\begin{gathered}
 \inferrule{\text{本部命題41・第一部公理6}}{K_2(h,i)}{\mathrm{Agrees}(i,\mathrm{ex}(x))}\\[.7em]
 \inferrule{\text{第一部命題29と}\color{added}\text{同じ因果秩序の必然性を捉える}}
 {\mathrm{Agrees}(i,\mathrm{ex}(x))\quad\text{同じ秩序で存在が一致}}{\mathrm{AsNecessary}(h,i)}
 \end{gathered}''',
'ThroughIIConstitution.II44','Ethica/Closed/RationalCertainty.lean')

edit('II','命題44の系1（訳）','II.44c1',
r'\Gamma_{44}(h,x,i)\land\mathrm{Wavers}(h,x,i,t)\to\mathrm{ImaginesAlternative}(h,x,i,t).',
'過去または未来についての揺れは、事物自体に別の因果秩序があることではない。理性による必然の把握と同じ対象・観点における揺れは両立しないとし、残る想像の経路に絞る。',
r'\inferrule{\text{命題44と}\color{added}\text{揺れの由来の二分}}{\mathrm{Wavers}(h,x,i,t)\quad\text{同じ観点での理性的必然性を排除}}{\mathrm{ImaginesAlternative}(h,x,i,t)}',
'ThroughIIConstitution.II44c1','Ethica/Closed/RationalCertainty.lean')

edit('II','命題44の系2（訳）','II.44c2',
r'\Gamma_{44}(h,x,i)\land G(g)\land x\ne g\land K_2(h,i)\to\mathrm{TrueIdea}(i)\land\mathrm{UnderAspect}(h,x,i).',
'第一の経路を扱う。命題44から認識された必然性を取り、第一部命題16でその同じ対象を神の本性と原因へ結ぶ。そこから永遠の相へ移る条件を明示した。第二の経路では命題37・38を用い、共通の性質が特定の個物の本質でないことから、時間を離れた把握へ移す。二経路の補完は別々である。',
r'\begin{gathered}\inferrule{\text{命題44・第一部命題16と}\color{added}\text{永遠の相への接続}}{\mathrm{AsNecessary}(h,i)\quad\mathrm{FollowsFromNature}(g,x)}{\mathrm{UnderAspect}(h,x,i)}\\[.7em]\inferrule{\text{命題37・38と}\color{added}\text{共通性から時間を離れた把握へ}}{\text{個物の本質でない共通性の十全な把握}}{\text{時間を指定しない永遠の相で把握}}\end{gathered}',
'ThroughIIConstitution.II44c2','Ethica/Closed/RationalCertainty.lean')

edit('II','命題45','II.45',
r'''\begin{aligned}
 G(g)\land\mathrm{Finite}(x)\land\mathrm{obj}(i)=\mathrm{ex}(x)&\to\\
 &\exists a\,[\mathrm{AttributeOf}(a,g)\land\mathrm{UnderAttr}(x,a)\\
 &{}\land\mathrm{FormalCause}(g,a,\mathrm{ex}(x))\land\mathrm{InvolvesAttr}(i,a)\\
 &{}\land\mathrm{InvolvesDivEss}(i,g)].
 \end{aligned}''',
'当の個物に割り当てられる属性と、観念が概念上含む属性を同じものとして追う。個物を当の属性のもとで知ることから、その個物のすべてを十全に知るとは言わない。 神が当の属性のもとで原因であり、結果の認識がその原因に依存するとしても、有限な個物の当の観念がその属性の概念まで明示的に含むとは限らない。第一部公理4を原因の資格ごとに適用できる読みでは、この移行は成り立つ。',
r'''\begin{gathered}
 \inferrule{\text{第一部命題14の系1・15、本部命題6と}\color{added}\text{属性による本質の表示}}
 {G(g)\quad\mathrm{Finite}(x)\quad\mathrm{obj}(i)=\mathrm{ex}(x)}{\mathrm{FormalCause}(g,a,\mathrm{ex}(x))}\\[.7em]
 \inferrule{\text{第一部公理4・命題19と}\color{added}\text{属性概念の内容}}
 {\mathrm{FormalCause}(g,a,\mathrm{ex}(x))}{\mathrm{InvolvesAttr}(i,a)\land\mathrm{InvolvesDivEss}(i,g)}
 \end{gathered}''',
'ThroughIIConstitution.II45','Ethica/Closed/RationalCertainty.lean')

edit('II','命題46','II.46',
r'''\begin{aligned}
 \Gamma_{46}\to{}&\mathrm{InvolvesDivEss}(j,g)\land\exists k\,[\mathrm{FeatureIdea}(k,\eta(g))\\
 &{}\land\mathrm{Perceived}(h,k)\land\mathrm{Adeq}(k)].
 \end{aligned}''',
r'$\Gamma_{46}$ は、現実の有限個物を表す観念 $j$ と当の精神が知覚する身体変状を指定する。$\eta(g)$ は神の本質に関わる共通性質。十全だとするのはこの性質についての観念であって、変状全体や個物の全履歴の説明ではない。 部分の観念も全体の観念も同じ神の本質に関わることから、どちらでも同一の性質によってそれを知るとは限らない。命題38を適用するには、神の本質の認識を与える同じ性質が両方にあることを示す必要がある。',
r'''\begin{gathered}
 \inferrule{\text{命題45と}\color{added}\text{神の本質に関わる性質の共通性}}{\Gamma_{46}}{\mathrm{InvolvesDivEss}(j,g)\quad\mathrm{Common}(\mathrm{Body},\eta(g))}\\[.7em]
 \inferrule{\text{共通概念の補題と}\color{added}\text{当の変状への適用}}
 {\text{神の本質に関わる共通性と実際の知覚}}{\exists k\,[\mathrm{FeatureIdea}(k,\eta(g))\land\mathrm{Adeq}(k)]}
 \end{gathered}''',
'ThroughIIConstitution.II46','Ethica/Closed/DivineKnowledgeAndVolition.lean')

edit('II','命題47','II.47',
r'''\begin{aligned}
 \Gamma(h,g)\to\exists b,j,e,o,i,k\,[&\mathrm{Direct}(h,b)\land\mathrm{Primary}(j,h)\land\mathrm{Joint}(b,e,o)\\
 &{}\land\mathrm{RepOcc}(i,b,o)\land\mathrm{Perceived}(h,i)\land\mathrm{InvolvesDivEss}(j,g)\\
 &{}\land\mathrm{FeatureIdea}(k,\eta(g))\land\mathrm{Perceived}(h,k)\land\mathrm{Adeq}(k)].
 \end{aligned}''',
'同じ精神の身体で生じた実際の変状を一つ取り、同じ神についての十全な共通概念を得る。自己・身体・外物を挙げる原文の経路のうち、ここでは一つの実際の身体変状がその働きを担う。第五部命題31では、ここで得た共通概念から属性の出発点を別条件で特定する。 当の精神に現にある観念が神の本質を十全な内容として含むと、命題45・46を認めた範囲で結論を得る。これとは別に、神の本質だけを取り出した独立の観念や、本人による明言までは導かない。 二人の共通モデルでは、命題45は両者の主観念に適用できる。だがこの命題47に現在の命題16を接続すると、変状を受ける身体が自分自身の作用の原因でもあることを要求する。第二の人の身体にはその因果関係がないため、この接続に必要な全条件は同時に成り立たない。外物からの変状が実際にあることや、その観念が知覚されることは保たれる。別経路では、変状の観念が当の身体を表すためその本性を含むという補完と、外部の作用原因を第一部公理4で観念の内容に結ぶ段階を分けた。この補完と共通の特徴を取り出す規則を明記すると、二人のどちらについても、身体が自分の作用を生むという前提なしに、同じ神の本質に関わる十全な観念を得る。変状観念そのものとは別の観念である。',
r'''\begin{gathered}
 \inferrule{\text{命題12・13と}\color{added}\text{接近できる身体変状}}
 {\Gamma(h,g)}{\mathrm{RepOcc}(i,b,o)\quad\mathrm{Perceived}(h,i)}\\[.7em]
 \inferrule{\text{命題46}}{\text{同じ神、主観念、現実の変状観念}}
 {\mathrm{FeatureIdea}(k,\eta(g))\quad\mathrm{Perceived}(h,k)\quad\mathrm{Adeq}(k)}
 \end{gathered}''',
'ThroughIIConstitution.II47','Ethica/Closed/DivineKnowledgeAndVolition.lean')

edit('II','命題48','II.48',
r'''\begin{aligned}
 \Gamma(h,g)\land\mathrm{Wills}(h,o)\to{}&\neg\mathrm{IndepWill}(h,o)\land\exists b,z\,[
    \mathrm{Direct}(h,b)\\
 &{}\land\mathrm{Primary}(z_1,h)\land z_2=o\land\mathrm{obj}(z_1)=\mathrm{ex}(b)\\
 &{}\land\mathrm{ThoughtExplanation}(g,z_1)\land
    \exists s\,(s_0=z\land\forall n\,\mathrm{Pred}(s_{n+1},s_n))].
 \end{aligned}''',
'実際に何かを肯定・否定する一つの作用について、有限な観念様態を起点に先行する原因をたどる。対象の身体と、観念の先行原因とは別である。独立な意志の源があればこの先行原因とは両立しない、と補う。 当の意志作用を有限な様態の現実の作用として同定すれば、第一部命題28から別の決定原因とその系列が出る。外的決定因がないという絶対的な自由をこの場合に否定するのであり、意志の働きそのものは否定しない。',
r'''\begin{gathered}
 \inferrule{\text{命題13・9と}\color{added}\text{意志作用の確定}}
 {\mathrm{Wills}(h,o)}{\exists s\,(s_0=z\land\forall n\,\mathrm{Pred}(s_{n+1},s_n))}\\[.7em]
 \inferrule{\color{added}\text{独立な源には外因がない}}
 {\mathrm{Pred}(s_1,z)\quad[\mathrm{IndepWill}(h,o)]^1}{\bot}
 \end{gathered}''',
'ThroughIIConstitution.II48','Ethica/Closed/DivineKnowledgeAndVolition.lean')

edit('II','命題49','II.49',
r'''\begin{aligned}
 \mathrm{Human}(h)\land\mathrm{AffirmMode}(h,v)\to\exists i\,[&
 \mathrm{IdeaOfMind}(i,h)\land\mathrm{Ess}_{\leftrightarrow}(v,\mu(i))\land v=\mu(i)].
 \end{aligned}''',
'肯定・否定がその観念と相互に依存することと、その同じ形式的様態であることを区別する。定義2は前者を与える。後者には、観念の構成をなす判断が別個の様態として加わらないという補完が要る。',
r'''\begin{gathered}
 \inferrule{\text{定義2と}\color{added}\text{当の判断と観念の結合}}
 {\mathrm{AffirmMode}(h,v)}{\exists i\,[\mathrm{IdeaOfMind}(i,h)\land\mathrm{Ess}_{\leftrightarrow}(v,\mu(i))]}\\[.7em]
 \inferrule{\color{added}\text{判断は別の様態を加えない}}
 {\mathrm{Ess}_{\leftrightarrow}(v,\mu(i))}{v=\mu(i)}
 \end{gathered}''',
'ThroughIIConstitution.II49','Ethica/Closed/DivineKnowledgeAndVolition.lean')

edit('II','命題49の系','II.49c',
r'\mathrm{Human}(h)\to\forall v\,[\mathrm{AffirmMode}(h,v)\leftrightarrow\exists i\,[\mathrm{IdeaOfMind}(i,h)\land v=\mu(i)]].',
'二方向を分ける。判断が観念の様態である方向は命題49、各観念がその構成的な判断を含む方向は別の補完である。意志作用の因果的な順序と、意志と知性の範囲が一致することを混同しない。',
r'\inferrule{\text{命題49と}\color{added}\text{観念は構成的な判断を伴う}}{\text{判断から観念、観念から判断}}{\mathrm{AffirmMode}(h,v)\leftrightarrow\exists i\,(\mathrm{IdeaOfMind}(i,h)\land v=\mu(i))}',
'ThroughIIConstitution.II49c','Ethica/Closed/DivineKnowledgeAndVolition.lean')

edit('III','命題9','III.9',
r'''\begin{aligned}
 \Gamma_9\to{}&
 [\forall i\,(\mathrm{Perceived}(h,i)\to[(\mathrm{Adeq}(i)\to C_i(h,i))\land
 (\neg\mathrm{Adeq}(i)\to C_i(h,i))])]\\
 &{}\land[\forall t\,\neg\mathrm{IntrinsicEndAt}(h,t)]\land\mathrm{AwareConatus}(h).
 \end{aligned}''',
r'$\Gamma_9$ は実在する有限な精神と、その身体に実際に生じた共同変状を指定する。命題7・8から、十全な観念を持つか否かにかかわらず続く努力を扱う。自己認識は第二部命題23の両方向から取り出し、努力の自覚はそこからの別の移行である。',
r'''\begin{gathered}
 \inferrule{\text{命題7・8と}\color{added}\text{観念の二場合への移送}}
 {\mathrm{Finite}(h)\quad\mathrm{Perceived}(h,i)}{C_i(h,i)\quad\text{終端は内から定まらない}}\\[.7em]
 \inferrule{\text{第二部命題23と}\color{added}\text{自己認識から努力の自覚へ}}
 {\text{当の身体に生じた現実の共同変状}}{\mathrm{AwareConatus}(h)}
 \end{gathered}''',
'ThroughIIIEmbodied.III09','Ethica/Closed/EmbodiedEffort.lean')

edit('III','命題10','III.10',
r'''\begin{aligned}
 \Gamma_{10}(h,g)\to\exists b,j\,[&\mathrm{Direct}(h,b)\land\mathrm{Primary}(j,h)\\
 &{}\land\mathrm{obj}(j)=\mathrm{ex}(b)\\
 &{}\land\forall i\,(\mathrm{ExcludesExistence}(i,b)\to\\
 &{}[\neg\mathrm{Perceived}(h,i)\land\mathrm{ContraryToMind}(i,h)])].
 \end{aligned}''',
'身体の現実存在を排除する当の観念が、その身体の破壊因との共存を要する場合を扱う。身体の危険や死を想像することまで否定しない。第二部命題13の同じ身体と主観念に命題5と7を適用する。 身体を破壊する事物を表す観念を排除しても、当の身体が現にないという誤った判断の観念までは排除できない。「身体の存在を排除する」が構成上の両立不能を指すなら、この局所例は適用されない。',
r'''\begin{gathered}
 \inferrule{\text{命題5と}\color{added}\text{身体を排除する観念が要する共存}}
 {\mathrm{ExcludesExistence}(i,b)\quad[\mathrm{Perceived}(h,i)]^1}{\bot}\\[.7em]
 \inferrule{\text{第二部命題13・本部命題7と}\color{added}\text{身体の存在を肯定する努力}}
 {\mathrm{Primary}(j,h)\quad\mathrm{obj}(j)=\mathrm{ex}(b)\quad\mathrm{ExcludesExistence}(i,b)}
 {\mathrm{ContraryToMind}(i,h)}
 \end{gathered}''',
'ThroughIIIEmbodied.III10','Ethica/Closed/EmbodiedEffort.lean')

edit('III','命題11','III.11',
r'''\begin{aligned}
 \Gamma_{11}\to{}&[\forall s,t\,(b_s<_B b_t\to h_s<_M h_t)]\\
 &{}\land(\mathrm{HelpsBody}(e,b)\to\mathrm{HelpsMind}(i,h))\\
 &{}\land(\mathrm{LimitsBody}(e,b)\to\mathrm{LimitsMind}(i,h)).
 \end{aligned}''',
r'$<_B,<_M$ は身体と精神のそれぞれの能力の比較であり、数値の尺度を共有しない。$s,t$ は比較する状態で、先後関係を前提にしない。第二部命題7が対応させるのは原因と観念の連結であり、能力の比較まで対応させる条件を補う。',
r'\inferrule{\text{第二部命題7と}\color{added}\text{能力の比較の方向を保つ}}{\text{同じ身体の変状と同じ観念の因果関係}}{b_s<_B b_t\to h_s<_M h_t}',
'ThroughIIIEmbodied.III11','Ethica/Closed/EmbodiedEffort.lean')

edit('III','命題12','III.12',
r'\Gamma_{\mathrm{img}}(h,g,b,e,o,s,t)\land\mathrm{BodilyGain}(b,e,s,t)\to\mathrm{SeeksImage}(h,e,t).',
r'$\Gamma_{\mathrm{img}}$ は、同じ有限な精神と当の身体、外部物体、身体変状、現前を遮らないことを指定する。第二部命題17で得た同じ観念について命題11の能力比較を行い、その増大を求める努力に結びつける。 同じ像とともに身体と精神の力が増す場合でも、その像を想像することを精神が求めるとは限らない。力が増したことから当の像を努力の手段として選ぶには、別の規則が必要である。',
r'''\begin{gathered}
 \inferrule{\text{第二部命題17・本部命題11と}\color{added}\text{同じ変状への対応}}
 {\Gamma_{\mathrm{img}}\quad\mathrm{BodilyGain}(b,e,s,t)}{\mathrm{MentalGain}(h,i,s,t)}\\[.7em]
 \inferrule{\text{命題6と}\color{added}\text{力を助ける現前像を求める}}
 {\mathrm{MentalGain}(h,i,s,t)\quad\text{同じ現前像}}{\mathrm{SeeksImage}(h,e,t)}
 \end{gathered}''',
'ThroughIIIEmbodied.III12','Ethica/Closed/EmbodiedEffort.lean')

edit('III','命題13','III.13',
r'''\begin{aligned}
 \Gamma_{\mathrm{img}}\land\mathrm{BodilyLoss}(b,e,s,t)\to\exists d\,[&
 \mathrm{ContraryImage}(d,e)\land\mathrm{SeeksCounterimage}(h,d,t)\\
 &{}\land(\mathrm{Imagines}(h,d,t)\to\mathrm{Blocks}(h,e,t))].
 \end{aligned}''',
'同じ変状が能力を妨げる場合を扱う。別の像を得ようとすることと、その像が実際に現れて妨げることを分ける。後者は条件文であり、もとの像が実際に消えたとか、外部の物体が消えたとは言わない。 元の像を排除できる別の像があっても、力を取り戻すために精神がその像の想起を求めるとは限らない。打ち消す像が選ばれる条件と、選ばれた像が現れると元の像を妨げる条件を分ける。',
r'''\begin{gathered}
 \inferrule{\text{命題11・第二部命題17と}\color{added}\text{打ち消す像の候補}}
 {\Gamma_{\mathrm{img}}\quad\mathrm{BodilyLoss}(b,e,s,t)}{\exists d\,\mathrm{ContraryImage}(d,e)}\\[.7em]
 \inferrule{\text{命題6と}\color{added}\text{力を妨げる像から離れる努力}}{\mathrm{ContraryImage}(d,e)}{\mathrm{SeeksCounterimage}(h,d,t)}
 \end{gathered}''',
'ThroughIIIEmbodied.III13','Ethica/Closed/EmbodiedEffort.lean')

edit('III','命題13の系','III.13c',
r'\Gamma_{\mathrm{img}}\land\mathrm{BodilyLoss}(b,e,s,t)\to\mathrm{AvoidsImage}(h,e,t).',
'命題13から同じ精神が打ち消す像を求める。これを元の像を避けることとみなす補完を置く。避ける努力が成功したという結論ではない。',
r'\inferrule{\text{命題13と}\color{added}\text{回避として数える条件}}{\mathrm{ContraryImage}(d,e)\quad\mathrm{SeeksCounterimage}(h,d,t)}{\mathrm{AvoidsImage}(h,e,t)}',
'ThroughIIIEmbodied.III13c','Ethica/Closed/EmbodiedEffort.lean')

edit('III','命題14','III.14',
r'\Gamma_{14}\vdash \operatorname{Recalls}(h,d,t)\land\operatorname{Feels}(h,y,t).',
r'$\Gamma_{14}$ は同一の身体に時点 $u$ で二つの変状があり、時点 $t$ でも一方の痕跡が働き、他方の現前を排除するものがない状況を表す。第二部命題18で他方の物体の想起を得る。その物体の想起から感情の再発を得る箇所には補完が要る。 他方の外物を実際に想起しても、過去の身体状態と感情がそのまま再発するとは限らない。外物の想起を認めたうえで、今回は連合した感情が起こらない場合を検査した。',
r'\begin{gathered}\inferrule{\text{第二部命題18}}{\text{同時の変状}\quad\text{一方の痕跡の再生}}{\operatorname{Recalls}(h,d,t)}\\[.7em]\inferrule{\color{added}\text{想起と元の感情を再接続}}{\operatorname{Recalls}(h,d,t)\quad\operatorname{Feels}(h,x,t)}{\operatorname{Feels}(h,y,t)}\end{gathered}',
'ThroughIIIEmbodied.III14','Ethica/Closed/AssociatedAffects.lean')

edit('III','命題15','III.15',
r'''\begin{gathered}
\Gamma_{15}=\Gamma_{14}\land\operatorname{EffCause}(e,x)\land
 \operatorname{Neutral}(h,x,t)\land\neg\operatorname{EffCause}(e,y),\\
\Gamma_{15}\vdash \operatorname{Feels}(h,y,t)\land\operatorname{Elicits}(h,e,y,t)
 \land\neg\operatorname{EffCause}(e,y).
\end{gathered}''',
r'中立的な感情の原因 $e$ が、連合したもう一つの感情 $y$ の偶然的なきっかけとなる。過去に同じ身体に生じた二つの変状と、いま実際に他方の対象 $d$ を思い出すことを条件として残す。同じ時点に二つの感情があるだけでは、それらが同じ手がかりで再発したことにはならない。どの事物にもそのような連合を構成できることと、欲望にも同じ経路が適用できることは、この式からは出ない。 実際にできた感情の連合については、中立な事物が偶然のきっかけとなる。任意の事物をそのように連合させられること、また喜び・悲しみだけでなく欲望にも同じ連合が成り立つことは、個々の連合に対する命題14からは従わない。',
r'\begin{gathered}\inferrule{\text{命題14}}{\text{共同経験と一方の再発}}{\operatorname{Feels}(h,y,t)}\\[.7em]\inferrule{\color{added}\text{再発した感情の偶然的誘発}}{\text{中立的なきっかけ }e\quad\operatorname{Feels}(h,y,t)\quad\neg\operatorname{EffCause}(e,y)}{\operatorname{Elicits}(h,e,y,t)}\end{gathered}',
'ThroughIIIEmbodied.III15','Ethica/Closed/AssociatedAffects.lean')

edit('III','命題15の系','III.15c',
r'\operatorname{Felt}_{k}(h,y,t)\land\operatorname{Elicits}(h,z,y,t)\vdash \operatorname{Orientation}_{k}(h,z,t).',
r'$k$ が喜びなら愛、悲しみなら憎しみへの移行を表す。命題13の備考に沿って、同じ感情に外部原因の観念が伴うことを使う。原因として思い浮かべることと、実際の作用因であることは別である。命題12と命題13の系を通る原文の努力・回避の経路は、この定理では再構成していない。',
r'\inferrule{\text{命題13の備考と}\color{added}\text{外部原因として思い浮かべる条件}}{\operatorname{Felt}_{k}(h,y,t)\quad\operatorname{Elicits}(h,z,y,t)}{\operatorname{Orientation}_{k}(h,z,t)}',
'ThroughIIIEmbodied.III15c','Ethica/Closed/AssociatedAffects.lean')

edit('III','命題16','III.16',
r'\Gamma_{16}\vdash \operatorname{Orientation}_{k}(h,z,t)\land\neg\operatorname{EffCause}(f,y).',
r'$f$ は二つの対象に共通して想像される特徴。$k$ は再発した感情の種類を表し、連合そのものからは決まらない。作用因でないと原文が言うのは、似ている当の特徴 $f$ のことであり、対象 $z$ 全体について作用因でないとは置かない。共通特徴によって感情が再び働く一歩には補完が要る。 似ていると捉えた特徴は、当の感情を再発させる学習済みの手がかりと同じとは限らない。特徴が同じでも別の事物に現れると連合が働かない場合を調べた。手がかりの作用まで同一だと認めれば、命題14・15の経路が使える。',
r'\begin{gathered}\inferrule{\color{added}\text{共通特徴による感情の誘発}}{\text{元の連合と同じ特徴 }f\quad\operatorname{Imagines}(h,z,t)}{\operatorname{Feels}(h,y,t)\quad\operatorname{Elicits}(h,z,y,t)}\\[.7em]\inferrule{\text{感情の分類と命題15の系}}{\operatorname{Felt}_{k}(h,y,t)\quad\operatorname{Elicits}(h,z,y,t)}{\operatorname{Orientation}_{k}(h,z,t)}\end{gathered}',
'ThroughIIIEmbodied.III16','Ethica/Closed/AssociatedAffects.lean')

edit('III','命題17','III.17',
r'''\begin{aligned}\Gamma_{17}\vdash{}&\operatorname{Love}(h,z,t)\land\operatorname{Hate}(h,z,t)\\
 &{}\land y_{+}\ne y_{-}\land\operatorname{EqualForce}(h,y_{+},y_{-},t).
\end{aligned}''',
r'同じ対象 $z$ を同じ時点 $t$ で愛し、かつ憎む。喜びと悲しみは別々の感情の寄与として扱う。強さが等しいことは比較の入力であり、精神全体の力が同時に増し減ることも、正味の変化が零になることも結論しない。 同じ対象を同じ時点に、直接の悲しみと連合した喜びの両方において捉えるなら、愛と憎しみの併存を示せる。元の二つの感情の大きさが等しいことは、転移した喜びと現在の悲しみが同じ強さになることまでは保証しない。',
r'''\begin{gathered}
\inferrule{\text{命題16}}{\text{似た特徴を通じた喜び}}{\operatorname{Love}(h,z,t)}
\quad
\inferrule{\color{added}\text{悲しみの直接原因の観念}}{\text{同じ }z\text{ による悲しみ}}{\operatorname{Hate}(h,z,t)}\\[.7em]
\inferrule{\text{連言導入}}{\operatorname{Love}(h,z,t)\quad\operatorname{Hate}(h,z,t)}
{\operatorname{Love}(h,z,t)\land\operatorname{Hate}(h,z,t)}
\end{gathered}''',
'ThroughIIIEmbodied.III17','Ethica/Closed/AssociatedAffects.lean')

edit('III','命題18','III.18',
r'''\begin{aligned}\Gamma_{18}\vdash\exists i\,[&\mathrm{Rep}(i,b,o)\land E(\mu(i))\land\mathrm{Seen}(h,i)\land\mathrm{Here}(h,e,i,t)\\
 &{}\land\forall r,q\,[\mathrm{IsolatedDates}(h,i,t,r,q)\to\\
 &\qquad(\mathrm{BodyAspect}(i,r)=\mathrm{BodyAspect}(i,q)\\
 &\qquad{}\land\mathrm{CoreAffect}(h,i,t,r)=\mathrm{CoreAffect}(h,i,t,q))]] .
 \end{aligned}''',
r'同じ時点 $t$ の当の観念 $i$ を取り、過去・現在・未来という対象の位置づけだけを変えて比較する。時間を指定する別の像を切り離したとき、同じ身体変状に対応するという補完を使う。出来事が実在することや、不確かさが生む揺れにも差がないことは示さない。 対象の像だけを取り出して同じ身体変状として読むなら、同じ規則でその像が与える感情は変わらない。過去や未来という時の像を添えたとき、判断の揺れや感情の全体まで同じとは言わない。 ただし、観念番号だけではどの身体作用かは決まらない。同じ観念が二つの作用を表す例があるため、別経路では人・身体・対象・作用・実際の時点・観念を一組に固定する。この条件で、二人のそれぞれについて参照される時だけを変えても、取り出した像の寄与が等しいことを確認した。第二の人の比較は身体が存続していた時点であり、後の想起を与えない（第五部命題21）。',
r'''\begin{gathered}
 \inferrule{\text{第二部命題17}}{\Gamma_{18}}{\exists i\,[\mathrm{Rep}(i,b,o)\land\mathrm{Here}(h,e,i,t)\land E(\mu(i))\land\mathrm{Seen}(h,i)]}\\[.7em]
 \inferrule{\color{added}\text{分離した像と同じ身体変状}}{\mathrm{Rep}(i,b,o)\quad\mathrm{Here}(h,e,i,t)\quad\mathrm{IsolatedDates}(h,i,t,r,q)}
 {\mathrm{BodyAspect}(i,r)=o=\mathrm{BodyAspect}(i,q)}\\[.7em]
 \inferrule{\text{等号の置換}}{\mathrm{BodyAspect}(i,r)=\mathrm{BodyAspect}(i,q)}
 {\mathrm{CoreAffect}(h,i,t,r)=\mathrm{CoreAffect}(h,i,t,q)}
 \end{gathered}''',
'ThroughIIIEmbodied.III18','Ethica/Closed/TemporalImages.lean')

edit('III','命題19','III.19',
r'''\begin{aligned}\Gamma_{19}\land\mathrm{Love}(h,e,t)\vdash{}&
 [\mathrm{PreservedImage}(h,e,x,t)\to\mathrm{Felt}_{+}(h,x,t)]\\
 &{}\land[\mathrm{DestroyedImage}(h,e,x,t)\to\mathrm{Felt}_{-}(h,x,t)] .
 \end{aligned}''',
r'第二部命題17で愛する対象を現前させる観念を取り出し、その観念が思惟の働きを支える場合に、命題12の想像の努力へつなぐ。命題17と同じモデルでは、対象を愛している一方、その対象が本人の身体を現に助けるとは限らない。したがってこの接続を、愛の定義からそのまま使うことはできない。保存の像はその努力を助け、破壊の像は同じ努力を妨げる。作用の助けと妨げを、当の喜びと悲しみに分類する補完を置く。像の働きの条件だけを取り出すと、同じモデルで対象の保存の像に対する喜びを導ける。 添字 $\mathrm{p}$ は対象を守ろうとする側、$\mathrm{a}$ は遠ざけようとする側を表す。同じ破壊の像でも、命題19は前者の反応を悲しみ、命題20は後者の反応を喜びとする。命題17のように愛と憎しみが両立する事例では、同じ像に結びつく二つの感情を別々に追う。 愛する事物に向かう特定の努力への寄与を、精神の力全体の変化とは区別する。他の要因も加えた差し引きの感情は逆方向にもなりうる。ただし原文を、当の像だけによる感情の寄与として読むなら、この例でそれを退けることはできない。',
r'''\begin{gathered}
 \inferrule{\text{命題12と}\color{added}\text{愛と身体の活動への接続}}{\Gamma_{19}\quad\mathrm{Love}(h,e,t)}{\mathrm{TendsTowardImage}(h,e,t)}\\[.7em]
 \inferrule{\color{added}\text{保存の像が同じ努力を助ける}}{\mathrm{TendsTowardImage}(h,e,t)\quad\mathrm{PreservedImage}(h,e,x,t)}{\mathrm{AidsEffort}(h,e,x,t)}\\[.7em]
 \inferrule{\color{added}\text{破壊の像が同じ努力を妨げる}}{\mathrm{TendsTowardImage}(h,e,t)\quad\mathrm{DestroyedImage}(h,e,x,t)}{\mathrm{HindersEffort}(h,e,x,t)}\\[.7em]
 \inferrule{\color{added}\text{助けを喜びとする分類}}{\mathrm{AidsEffort}(h,e,x,t)}{\mathrm{Felt}_{+}(h,x,t)}
 \quad\inferrule{\color{added}\text{妨げを悲しみとする分類}}{\mathrm{HindersEffort}(h,e,x,t)}{\mathrm{Felt}_{-}(h,x,t)}
 \end{gathered}''',
'ThroughIIIEmbodied.III19','Ethica/Closed/TemporalImages.lean')

edit('III','命題20','III.20',
r'\Gamma_{20}\land\mathrm{Hate}(h,e,t)\land\mathrm{DestroyedImage}(h,e,x,t)\vdash\mathrm{Felt}_{+}(h,x,t).',
r'第二部命題17で憎む対象を現前させる観念を取り出し、その観念が思惟の働きを妨げる場合に、命題13の排除の努力へつなぐ。その対抗する像が現に見えているとはしない。命題17と同じモデルでは、対象を憎んでいても、その対象が現に身体を妨げるという関係は成り立たない。対象の破壊を想像するとその努力が助けられると置き、命題19と同じ分類で喜びを導く。対象が実際に破壊されるとは言わない。ここでの $\mathrm{a}$ は対象を遠ざけようとする側で、命題19の $\mathrm{p}$ とは別である。同じ破壊の像に対しても、発生する喜びを命題19の悲しみと同一視しない。 憎む事物を取り除く像が特定の努力を助けることと、その場で本人の感情全体が喜びに傾くことは別である。原文を、この像に由来する喜びの寄与に限って読むなら、感情全体の反例は適用されない。',
r'''\begin{gathered}
 \inferrule{\text{命題13と}\color{added}\text{憎しみと身体の活動への接続}}{\Gamma_{20}\quad\mathrm{Hate}(h,e,t)}{\exists d\,[\mathrm{ContraryImage}(d,e)\land\mathrm{SeeksCounterimage}(h,d,t)]}\\[.7em]
 \inferrule{\color{added}\text{破壊の像が排除の努力を助ける}}{\mathrm{SeeksCounterimage}(h,d,t)\quad\mathrm{ContraryImage}(d,e)\quad\mathrm{DestroyedImage}(h,e,x,t)}{\mathrm{AidsEffort}(h,e,x,t)}\\[.7em]
 \inferrule{\color{added}\text{助けを喜びとする分類}}{\mathrm{AidsEffort}(h,e,x,t)}{\mathrm{Felt}_{+}(h,x,t)}
 \end{gathered}''',
'ThroughIIIEmbodied.III20','Ethica/Closed/TemporalImages.lean')

edit('III','命題21','III.21',
r'''\begin{aligned}\Gamma_{21}\land\mathrm{Love}(h,e,t)\vdash{}&
 [\mathrm{DepictsJoy}_{\mathrm{p}}(h,e,x,t)\to\mathrm{Felt}_{+}(h,x,t)]\\
 &{}\land[\mathrm{DepictsSadness}_{\mathrm{p}}(h,e,x,t)\to\mathrm{Felt}_{-}(h,x,t)].
 \end{aligned}''',
r'愛する相手の喜びをその相手の保存に、悲しみを破壊に向かう像として捉える二つの条件を置き、命題19を直接使う。原文は感情の大小も移ると述べるが、証明した式は喜び・悲しみの向きまでである。 感情の向きが相手と同じことは、その大きさの順序が保たれることを意味しない。愛する相手の喜びがより大きいときにも、観察者の喜びは正のままで、より小さくなる局所例を作った。非減少の関係を別に示す必要がある。 選んだ像に限る別経路では、身体の変状と観念の存在対象を同一視せず、保存・破壊として描かれた向きと、実際に感じられる向きだけを照合する。',
r'''\begin{gathered}
 \inferrule{\color{added}\text{他者の喜びを保存として捉える}}{\mathrm{DepictsJoy}_{\mathrm{p}}(h,e,x,t)}{\mathrm{PreservedImage}(h,e,x,t)}
 \quad\inferrule{\color{added}\text{他者の悲しみを破壊として捉える}}{\mathrm{DepictsSadness}_{\mathrm{p}}(h,e,x,t)}{\mathrm{DestroyedImage}(h,e,x,t)}\\[.7em]
 \inferrule{\text{命題19}}{\text{保存または破壊の像}\quad\mathrm{Love}(h,e,t)}{\text{それぞれ同じ向きの感情}}
 \end{gathered}''',
'ThroughIIIEmbodied.III21Direction','Ethica/Closed/TemporalImages.lean')

edit('III','命題22','III.22',
r'''\begin{aligned}\Gamma_{22}\land\mathrm{Love}(h,e,t)\land\mathrm{DepictsCause}(h,e,x,z,t)\vdash{}&
 [\mathrm{DepictsJoy}_{\mathrm{p}}(h,e,x,t)\to\mathrm{Love}(h,z,t)]\\
 &{}\land[\mathrm{DepictsSadness}_{\mathrm{p}}(h,e,x,t)\to\mathrm{Hate}(h,z,t)] .
 \end{aligned}''',
r'命題21で示した感情の向きだけを使う。相手の感情の原因として想像された $z$ が、自分に生じた感情にも外部原因の観念として伴うと置き、愛または憎しみの定義を適用する。 移行した喜び・悲しみに、当の人物を外的原因とする観念が伴うと認めれば、その人物への愛・憎しみが定義から出る。実際にその人物が原因だったかどうかとは別である。 共通モデルでは、相手108についての像から生じる喜びを第三者120に帰属させられるが、120をその喜びの作用因だとはいえない。',
r'''\begin{gathered}
 \inferrule{\text{命題21の感情の向き}}{\text{相手 }e\text{ の喜びまたは悲しみの像}}{\mathrm{Felt}_{k}(h,x,t)}\\[.7em]
 \inferrule{\color{added}\text{外部原因の観念が当の感情にも伴う}}{\mathrm{Felt}_{k}(h,x,t)\quad\mathrm{DepictsCause}(h,e,x,z,t)}{\mathrm{Attrib}(h,z,x,t)}\\[.7em]
 \inferrule{\text{命題13の備考：愛と憎しみ}}{\mathrm{Felt}_{k}(h,x,t)\quad\mathrm{Attrib}(h,z,x,t)}{\mathrm{Orientation}_{k}(h,z,t)}
 \end{gathered}''',
'ThroughIIIEmbodied.III22','Ethica/Closed/TemporalImages.lean')

edit('III','命題23','III.23',
r'''\begin{aligned}\Gamma_{23}\land\mathrm{Hate}(h,e,t)\vdash{}&
 [\mathrm{DepictsSadness}_{\mathrm{a}}(h,e,x,t)\to\mathrm{Felt}_{+}(h,x,t)]\\
 &{}\land[\mathrm{DepictsJoy}_{\mathrm{a}}(h,e,x,t)\to\mathrm{Felt}_{-}(h,x,t)] .
 \end{aligned}''',
r'憎む相手の悲しみを破壊に向かう像として捉えたときの喜びは、命題20をそのまま使える。相手の喜びの像が同じ相手を排除しようとする努力を妨げる一歩には補完が要る。原文の感情の大小は、この式には含めない。 逆向きの感情が生じるとしても、対象の感情の大きさの順序まで保存するとは限らない。対象の悲しみが増すと自分の喜びは正のままで減る局所例は、向きの移行と大きさの移行を区別する。 同じ作用・同じ像について、保とうとする側と排除しようとする側では、相手の感情の描写と当人の反応との対応が反転する。相手が実際にその感情を持つことや、反応の強度までは確認しない。',
r'''\begin{gathered}
 \inferrule{\text{命題20}}{\text{相手の悲しみを破壊の像として捉える}}{\mathrm{Felt}_{+}(h,x,t)}\\[.7em]
 \inferrule{\color{added}\text{保存の像が排除の努力を妨げる}}{\text{命題13の排除の努力}\quad\text{相手の喜びを保存の像として捉える}}
 {\mathrm{HindersEffort}(h,e,x,t)}\\[.7em]
 \inferrule{\color{added}\text{妨げを悲しみとする分類}}{\mathrm{HindersEffort}(h,e,x,t)}{\mathrm{Felt}_{-}(h,x,t)}
 \end{gathered}''',
'ThroughIIIEmbodied.III23Direction','Ethica/Closed/SocialResponses.lean')

edit('III','命題24','III.24',
r'''\begin{aligned}\Gamma_{24}\land\mathrm{Hate}(h,e,t)\land\mathrm{DepictsCause}(h,e,x,z,t)\vdash{}&
 [\mathrm{DepictsJoy}_{\mathrm{a}}(h,e,x,t)\to\mathrm{Hate}(h,z,t)]\\
 &{}\land[\mathrm{DepictsSadness}_{\mathrm{a}}(h,e,x,t)\to\mathrm{Love}(h,z,t)] .
 \end{aligned}''',
r'原文の「命題22と同様」は、愛する相手についての命題22の結論を憎む相手にも当てはめるという意味ではない。感情の向きは命題23から得て、外部原因の観念から愛憎に移る一歩だけを命題22と共有する。強さの比較は使わない。 当の人物に帰せられる喜び・悲しみの向きを命題23で反転させ、命題22と同じ合成を行う。原因帰属を、もとの相手への憎しみと別の人物に混同しない。 共通モデルでは、第三者120への喜びの帰属を反転の経路でも得た。他方、悲しみの同じ感情トークンを120へ帰属させることはできない。相手についての風景と第三者への帰属を入れ替えない。',
r'''\begin{gathered}
 \inferrule{\text{命題23}}{\text{憎む相手 }e\text{ の喜びまたは悲しみの像}}
 {\text{当人 }h\text{ には逆の向きの感情}}\\[.7em]
 \inferrule{\text{命題22と同じ外部原因の帰属}}{\mathrm{Felt}_{k}(h,x,t)\quad\mathrm{DepictsCause}(h,e,x,z,t)}
 {\mathrm{Orientation}_{k}(h,z,t)}
 \end{gathered}''',
'ThroughIIIEmbodied.III24','Ethica/Closed/SocialResponses.lean')


edit('III','命題25','III.25',
r'''\begin{aligned}\Gamma_{25}\land(\Gamma_{\mathrm{self}}\lor\Gamma_{\mathrm{loved}})\vdash{}&
 [\mathrm{DepictsJoy}_{\mathrm{p}}(h,e,x,t)\to\mathrm{AffirmsOf}(h,e,u,t)]\\
 &{}\land[\mathrm{DepictsSadness}_{\mathrm{p}}(h,e,x,t)\to\mathrm{RejectsOf}(h,e,u,t)] .
 \end{aligned}''',
r'愛する相手の場合は命題21で感情の向きを得る。自分については、自分の喜び・悲しみとして描くことが当人にその感情を起こす、という条件を別に置く。感情の事例 $x$ は、肯定・否定しようとする内容 $u$ ではない。第二部命題17から $u$ を現前させる同じ観念を取り出し、その観念による思惟への助け・妨げを明示して、命題12・13と同じ持続への努力に接続する。肯定・否定しようとする努力であり、真偽の判定ではない。共通モデルでは、感情51・52と別の内容120を同じ身体の別の作用のもとで結び、愛する相手108について両方向の努力を確認した。自分の場合を共通モデルで実証したわけではない。',
r'''\begin{gathered}
 \inferrule{\text{命題21または}\color{added}\text{自分についての感情の条件}}
 {\text{自分または愛する相手についての喜び・悲しみの像}}{\mathrm{Felt}_{k}(h,x,t)}\\[.7em]
 \inferrule{\text{第二部命題17、命題6と}\color{added}\text{思惟への助け・妨げ}}
 {\text{別の内容 }u\text{ の現前}\quad\mathrm{Felt}_{k}(h,x,t)\quad\text{同じ作用での結び付き}}
 {\text{内容 }u\text{ の像を保つ、または排除しようとする}}\\[.7em]
 \inferrule{\color{added}\text{肯定・否定への接続}}
 {\text{相手 }e\text{ に関する内容 }u\text{ の像を保つ、または排除しようとする}}
 {\text{相手 }e\text{ について }u\text{ を肯定・否定する努力}}
 \end{gathered}''',
'ThroughIIIEmbodied.III25Presented','Ethica/Closed/SocialResponses.lean')

edit('III','命題26','III.26',
r'''\begin{aligned}\Gamma_{26}\land\mathrm{Hate}(h,e,t)\vdash{}&
 [\mathrm{DepictsSadness}_{\mathrm{a}}(h,e,x,t)\to\mathrm{AffirmsOf}(h,e,u,t)]\\
 &{}\land[\mathrm{DepictsJoy}_{\mathrm{a}}(h,e,x,t)\to\mathrm{RejectsOf}(h,e,u,t)] .
 \end{aligned}''',
r'命題23で観察者の感情の向きを反転させ、命題25と同じく、反応 $x$ と相手についての内容 $u$ を結ぶ。共通モデルでは、108について120が表す内容を、喜び51の経路では肯定し、悲しみ52の経路では否定しようとする。二つの条件で生じる努力であり、同じ内容を同時に真かつ偽と判定したのではない。感情51または52自体を、自分の身体に作用した別の物体として扱う読みはこの共通モデルで成立しない。',
r'''\begin{gathered}
 \inferrule{\text{命題23}}{\text{憎む相手についての悲しみ・喜びの像}}
 {\text{当人には喜び・悲しみ}}\\[.7em]
 \inferrule{\text{命題25と同じ肯定・否定への経路}}
 {\text{別の内容 }u\text{ の現前}\quad\mathrm{Felt}_{k}(h,x,t)\quad\text{同じ作用での結び付き}}
 {\text{相手 }e\text{ について }u\text{ を肯定・否定する努力}}
 \end{gathered}''',
'ThroughIIIEmbodied.III26Presented','Ethica/Closed/SocialResponses.lean')

edit('III','命題27','III.27',
r'''\begin{aligned}\Gamma_{27}\vdash\exists i,x\,[&
 \mathrm{Rep}(i,b,o)\land\mathrm{Here}(h,e,i,t)\\
 &{}\land\mathrm{ResponseOfKind}(b,i,x,k)\land\mathrm{Felt}_{k}(h,x,t)] .
 \end{aligned}''',
r'当人の身体と外部の身体の本性を、第二部命題16で得た当の観念 $i$ がともに含む。その観念が相手を現前するものとして表し、当の感情を描くところから、似た身体に同じ種類の反応が現れるという条件を置く。同じ強度までは示さず、相手の感情が実際に生じたとも仮定しない。 他者が身体のある特徴において自分と似ていても、その感情に関わる身体変状まで同じ型になるとは限らない。身体の類似が当の変状へ移るには、どの特徴の類似が作用に関わるかを示す必要がある。別の時系列版 \texttt{III27AtEarlierNeutrality} は、当の出来事とそれ以前を分ける。共通モデルの最初の記録時点に限って先行する愛憎がなく、当の観念8・一方の身体作用において喜び51を確認した。記録の外の過去についての主張ではない。',
r'''\begin{gathered}
 \inferrule{\text{第二部命題16と17の現前の規定}}
 {\text{当人の身体に生じた変状 }o}
 {\exists i\,[\mathrm{Rep}(i,b,o)\land\mathrm{Here}(h,e,i,t)\land\text{両方の身体の本性の関与}]}\\[.7em]
 \inferrule{\color{added}\text{身体の類似から同種の反応へ}}
 {\text{両方の本性の関与}\quad\text{当の観念が相手の感情を描く}}
 {\exists x\,\mathrm{ResponseOfKind}(b,i,x,k)}\\[.7em]
 \inferrule{\color{added}\text{先行感情のない観察者に生じる}}
 {\mathrm{ResponseOfKind}(b,i,x,k)\quad\text{当の観念の知覚と現前}}
 {\mathrm{Felt}_{k}(h,x,t)}
 \end{gathered}''',
'ThroughIIIEmbodied.III27','Ethica/Closed/ImitatedAffects.lean')

edit('III','命題27の系1','III.27c1',
r'''\begin{aligned}\Gamma_{27c1}\vdash{}&
 [\mathrm{DepictsJoyOf}(e)\to\mathrm{Love}(h,z,t)]\\
 &{}\land[\mathrm{DepictsSadnessOf}(e)\to\mathrm{Hate}(h,z,t)] .
 \end{aligned}''',
r'似た相手 $e$ にも、原因と見なす第三者 $z$ にも、先行感情がない場面を取る。命題27によって当の観念から自分の感情を得る。同じ観念で $e$ の感情の原因と見なした $z$ へ、自分の感情の原因を帰属する条件が要る。愛憎への移行は命題22と共有する。時系列版では喜びについて、同じ像で原因と見なした120への帰属を確認した。120がその喜びの作用因だとは言えない。',
r'''\begin{gathered}
 \inferrule{\text{命題27}}{\text{同じ観念 }i\text{ が }e\text{ の感情を描く}}{\mathrm{Felt}_{k}(h,x,t)}\\[.7em]
 \inferrule{\text{命題22と同じ帰属の推論、}\color{added}\text{同じ像での原因の移送}}
 {\text{同じ像で原因と見なされる }z\quad\mathrm{Felt}_{k}(h,x,t)}
 {\mathrm{Orientation}_{k}(h,z,t)}
 \end{gathered}''',
'ThroughIIIEmbodied.III27c1','Ethica/Closed/ImitatedAffects.lean')

edit('III','命題27の系2','III.27c2',
r'''\begin{aligned}\Gamma_{27c2}\land\mathrm{Felt}_{-}(h,x,t)\vdash
 \neg[\mathrm{Hate}(h,e,t)\land\mathrm{DepictsSadness}(h,e,x,t)] .
 \end{aligned}''',
r'命題23による喜びが、同情によって悲しい当の反応 $x$ に対応するときに矛盾する。別の反応まで同一と置かなければ、同じ時点に別経路で抱かれる憎しみは排除しない。',
r'''\inferrule{\text{同じ反応が喜びと悲しみになる矛盾}}
 {\inferrule{\text{命題23}}{\mathrm{Hate}(h,e,t)\quad\mathrm{DepictsSadness}(h,e,x,t)}{\mathrm{Felt}_{+}(h,x,t)}
 \quad\mathrm{Felt}_{-}(h,x,t)}
 {\neg[\mathrm{Hate}(h,e,t)\land\mathrm{DepictsSadness}(h,e,x,t)]}''',
'ThroughIIIEmbodied.III27c2','Ethica/Closed/ImitatedAffects.lean')

edit('III','命題27の系3','III.27c3',
r'''\begin{aligned}\Gamma_{27c3}\vdash\exists x,d\,[&
 \mathrm{Felt}_{-}(h,x,t)\land\mathrm{ContraryImage}(d,y)\\
 &{}\land\mathrm{SeeksCounterimage}(h,d,t)\land\mathrm{AimsToRelieve}(h,e,y,t)] .
 \end{aligned}''',
r'相手 $e$ の苦しみの原因を $y$、当人の同情の反応を $x$ として区別する。命題27で得る悲しみを同じ原因 $y$ に結びつけ、その現前を打ち消す像を求めることを命題13から得る。これが相手の苦しみを除こうとする方向に向かうと置く。現実に原因を取り除いたことや、相手本人を除くことは意味しない。',
r'''\begin{gathered}
 \inferrule{\text{命題27と}\color{added}\text{同情と苦しみの原因を接続}}
 {\text{同じ反応 }x\quad\text{相手の苦しみをもたらす }y}
 {\text{当人も悲しみ、}y\text{ がその身体を妨げる}}\\[.7em]
 \inferrule{\text{命題13}}{y\text{ の像と、当人の身体への妨げ}}{\exists d\,[\mathrm{ContraryImage}(d,y)\land\mathrm{SeeksCounterimage}(h,d,t)]}\\[.7em]
 \inferrule{\color{added}\text{苦しみを除こうとする努力への接続}}
 {\text{その原因を打ち消す像を求める}}{\mathrm{AimsToRelieve}(h,e,y,t)}
 \end{gathered}''',
'ThroughIIIEmbodied.III27c3FromImitation','Ethica/Closed/ImitatedAffects.lean')

edit('III','命題28','III.28',
r'''\begin{aligned}
 \Gamma_{28}^{+}\land\mathrm{Felt}_{+}(h,x,t)\land\mathrm{Attrib}(h,e,x,t)
 &\vdash\mathrm{AimToProduce}(h,e,t),\\
 \Gamma_{28}^{-}\land\mathrm{Hate}(h,e,t)\land\mathrm{DestroyedImage}(h,e,x,t)
 &\vdash\mathrm{AimToRemove}(h,e,t).
 \end{aligned}''',
r'肯定側では、喜びと当の外部原因の観念から命題13備考の愛の条件を満たし、命題19で用いた身体の活動への接続と命題12を再使用する。像を求めることから現実の成立を目指すことへの移行は補完である。否定側で目指す結果 $z$ は憎む対象 $e$ とは別に取り、その結果が当の対象 $e$ の排除を意味することを明示する。実現の成功は示さない。 外物が存在するよう想像する努力と、それに対応する身体の働きがあっても、その外物を現実に存在させることに向けた働きとは限らない。想像の維持と、想像された事態そのものを起こすための実践を分ける。肯定側の別経路 \texttt{III28PresentedPromote} は、命題27の系1で喜びを帰属した120について、実践上の選択肢があることを独立に置き、成立を目指すところまでを示す。共通モデルの後の時点では120が現存しないので、成立を目指すことからその後の現存は言えない。 否定側の別経路 \texttt{III28PresentedRemove} は、対象108の像と別の像120に作用を一つずつ割り当てる。120が表す結果を目指せることと、その結果が当の108の除去を意味することを個別に置けば、除去を目指すところまで進める。',
r'''\begin{gathered}
 \inferrule{\text{命題13備考と命題19の支持条件、命題12}}
 {\mathrm{Felt}_{+}(h,x,t)\quad\mathrm{Attrib}(h,e,x,t)}
 {\mathrm{TendsTowardImage}(h,e,t)}\\[.7em]
 \inferrule{\color{added}\text{像の努力から成立への志向}}
 {\mathrm{TendsTowardImage}(h,e,t)}{\mathrm{AimToProduce}(h,e,t)}\\[.7em]
 \inferrule{\color{added}\text{排除と同じ対象の接続}}
 {\text{命題20と肯定側で得た }\mathrm{AimToProduce}(h,z,t)\quad\mathrm{RemovalOutcome}(h,z,e,t)}
 {\mathrm{AimToRemove}(h,e,t)}
 \end{gathered}''',
'ThroughIIIEmbodied.III28Promote / III28Remove','Ethica/Closed/PracticalImages.lean')

edit('III','命題29','III.29',
r'''\begin{aligned}\Gamma_{29}\vdash{}&
 [\mathrm{DepictsJoyOf}(e)\to\mathrm{Undertakes}(h,a,t)]\\
 &{}\land[\mathrm{DepictsSadnessOf}(e)\to\mathrm{Withholds}(h,a,t)] .
 \end{aligned}''',
r'命題27の適用条件を保ち、似た人物への先行感情のない場合を扱う。喜びの側は、行為 $a$ とそれを示す身体的な像の担い手 $v$ を区別して命題28を使う。悲しみの側の差し控えは、すでに起きた行為の除去と同じではない。どちらも、当人が現実に実行したという結論は含まない。 他人の喜びや嫌悪を当の同じ行為について模倣し、その行為を促進または回避する努力に命題28を適用する。努力の有無と、その行為を実際にしたかどうかは別である。先行する愛憎を区別した喜びの経路 \texttt{III29FromEarlierJoy} では、像の担い手120と、それが表す行為105を分けた。行為105は実践の目標になるが、それを現に行ったことも、行為105そのものが喜びの外的原因と見なされたことも、この共通モデルでは成り立たない。',
r'''\begin{gathered}
 \inferrule{\text{命題27と}\color{added}\text{当の行為への評定の帰属}}
 {\text{他者の評定を示す当の観念 }i}
 {\text{当人の同種の感情と、行為 }a\text{ への帰属}}\\[.7em]
 \inferrule{\color{added}\text{担い手への評定の移送}}
 {\text{行為 }a\text{ を示す担い手 }v\quad\text{行為 }a\text{ への帰属}}
 {\text{命題28を適用できる }v\text{ への帰属}}\\[.7em]
 \inferrule{\text{命題28と}\color{added}\text{担い手の志向から行為への志向}}
 {\text{喜び}\quad\mathrm{AimToProduce}(h,v,t)}{\mathrm{Undertakes}(h,a,t)}
 \quad
 \inferrule{\color{added}\text{否定的な評定から差し控え}}
 {\text{悲しみと帰属}}{\mathrm{Withholds}(h,a,t)}
 \end{gathered}''',
'ThroughIIIEmbodied.III29','Ethica/Closed/PracticalImages.lean')

edit('III','命題30','III.30',
r'''\begin{aligned}
 \Gamma_{30}\land\mathrm{PerformedIn}(h,a,o,t)\vdash\exists i,x\,[&
 \mathrm{Rep}(i,b,o)\land\mathrm{Felt}_{k}(h,x,t)\\
 &{}\land\mathrm{SeesSelfAsCause}(h,a,x,t)].
 \end{aligned}''',
r'命題27で当の観念に結びつく反応を得る。第二部命題23では自分の身体に起きた同じ変状を通じて自己認識を得る。ただし自己を認識しただけで自分が感情の原因だとはいえない。自分が行った当の行為を原因として描くことと、模倣した感情にその観念が伴うことを結ぶ補完を置く。 自分の行為を自覚し、他人の喜び・悲しみが自分に移っても、移った感情に自分自身を原因とする観念が必ず伴うとは限らない。自己認識があることと、それが同じ感情の原因として現れることを分ける。時系列版 \texttt{III30AtEarlierNeutrality} は、第二部命題23の媒介された自己認識と、当の行為を行ったという条件を組み合わせる。共通モデルでは行為106について喜び51の原因を自分に帰す経路を得たが、命題29で目指しただけの別の行為105にはその帰属がない。',
r'''\begin{gathered}
 \inferrule{\text{命題27}}{\text{同じ変状を表す観念 }i\quad\text{相手の感情の像}}
 {\mathrm{Felt}_{k}(h,x,t)}\\[.7em]
 \inferrule{\text{第二部命題23}}{\text{当人の身体に生じた同じ変状 }o}{\mathrm{KnowsSelf}(h)}\\[.7em]
 \inferrule{\color{added}\text{同じ行為への自己原因帰属}}
 {\mathrm{KnowsSelf}(h)\quad\text{当の行為を原因として描く像}\quad\mathrm{Felt}_{k}(h,x,t)}
 {\mathrm{SeesSelfAsCause}(h,a,x,t)}
 \end{gathered}''',
'ThroughIIIEmbodied.III30','Ethica/Closed/PracticalImages.lean')

edit('III','命題31','III.31',
r'''\begin{aligned}
 &\Gamma_{31}\land\mathrm{Holds}_{s}(h,z,t)\land\mathrm{EarlierSupport}(h,z,s)\vdash\mathrm{Holds}_{s}(h,z,t)\\
 &\qquad{}\land\mathrm{EarlierSupport}(h,z,s)\land\mathrm{ImitatedSupport}(h,e,z,s),\\
 &\mathrm{Love}(h,z,t)\land\mathrm{Hate}(h,z,t)\vdash\mathrm{OpposedOnSameObject}(h,z,t).
 \end{aligned}''',
r'先行感情がないという条件は、模倣する相手 $e$ に関するもので、すでに評価のある対象 $z$ に関するものではない。命題27で得られる感情の種類に加え、同じ対象へ向けられる条件を置く。もとの支えと模倣からの支えを併記することは、原文の「いっそう確かに」の時間的な持続性を証明することとは異なる。反対の向きは同じ対象・同じ時刻の愛憎であり、同じ反応そのものが二種類だとは言わない。 同じ対象について二つの感情が同時に実際に生じれば動揺と言える。新しい原因が加わったその時に愛が支えられても、時間を通じてより安定することは別である。「いっそう堅く」が今の支えだけをいう読みは残る。共通モデルの限られた喜びの経路では、同じ対象120を支える既存の記録と模倣による記録が同じ事例に揃う。それでも対象への愛を支える事例は増えない。これは以前からの愛の履歴や強度の増加を確認したという意味ではない。',
r'''\begin{gathered}
 \inferrule{\text{命題27と}\color{added}\text{同じ対象への向きの継承}}
 {\text{相手 }e\text{ の姿勢を描く観念}}{\mathrm{Holds}_{s}(h,z,t)}\\[.7em]
 \inferrule{\color{added}\text{模倣による支えの帰属}}
 {\mathrm{Holds}_{s}(h,z,t)\quad\text{当の模倣の反応}}
 {\mathrm{ImitatedSupport}(h,e,z,s)}\\[.7em]
 \inferrule{\text{連言導入}}{\mathrm{EarlierSupport}(h,z,s)\quad\mathrm{ImitatedSupport}(h,e,z,s)}
 {\text{両方の支えを保持する}}
 \end{gathered}''',
'ThroughIIIEmbodied.III31 / III31Conflict','Ethica/Closed/ReciprocalImages.lean')

edit('III','命題31の系','III.31c',
r'\Gamma_{31c}\land\mathrm{Felt}_{+}(h,x,t)\land\mathrm{AgreementOutcome}(e,z,v,s)\vdash\mathrm{AimsAtAgreement}(h,e,z,t,s).',
r'他者と同じ対象に同じ態度を取る結果 $v$ が喜びの原因として想像される場合、命題28からそれを目指す。命題31で得た複数の支えだけでは、この結果を誰もが喜ぶとは出ないので、その移行を式の前提に残す。他者の評価が実際に変わるとは言わない。',
r'''\begin{gathered}
 \inferrule{\text{命題28}}{\text{一致を示す結果 }v\text{ を喜びの原因として表す}}{\mathrm{AimToProduce}(h,v,t)}\\[.7em]
 \inferrule{\color{added}\text{一致の結果に向かう努力}}{\mathrm{AimToProduce}(h,v,t)\quad\mathrm{AgreementOutcome}(e,z,v,s)}
 {\mathrm{AimsAtAgreement}(h,e,z,t,s)}
 \end{gathered}''',
'ThroughIIIEmbodied.III31c','Ethica/Closed/ReciprocalImages.lean')

edit('III','命題32','III.32',
r'\begin{aligned}&\Gamma_{32}\land\mathrm{RivalEnjoyment}(h,e,z,t)\land\mathrm{ExclusivePossession}(h,e,z)\\&\qquad\vdash\mathrm{AimsToEndHolding}(h,e,z,t).\end{aligned}',
r'相手 $e$ の喜びを、命題27と外部原因の帰属により、同じ物 $z$ への愛につなげる。相手の排他的な保有を自分の享受の妨げとして捉える条件を置き、それが続かないという結果を命題28で目指す。排除する対象は保有という障害であって、その人ではない。知覚される実践の像が用意できるという条件は別に明示する。 同時に一人しか持てなくても、相手の現在の所有がこちらの望む将来の所有を妨げると想像するとは限らない。後で譲り受ける場合と、同時に相手を排除しなければ得られないと見なす場合を分ける。共通モデルの予約例では、一つの対象への許可を時刻ごとに一人に限っても、相手の枠と自分の枠は両立する。予約は現実の所有を意味せず、相手を外そうとする意図はそこから出ない。',
r'''\begin{gathered}
 \inferrule{\text{命題27と同じ対象への帰属}}{\text{他者がその物を享受する像}}{\mathrm{Love}(h,z,t)}\\[.7em]
 \inferrule{\color{added}\text{排他的な享受を障害として捉える}}{\mathrm{Love}(h,z,t)\quad\mathrm{ExclusivePossession}(h,e,z)}
 {\text{障害 }p\text{ の像と、それに対する憎しみ}}\\[.7em]
 \inferrule{\text{命題28と}\color{added}\text{保有の終了への志向}}{\text{障害 }p\text{ を除く志向と、その具体的な結果}}
 {\mathrm{AimsToEndHolding}(h,e,z,t)}
 \end{gathered}''',
'ThroughIIIEmbodied.III32','Ethica/Closed/ReciprocalImages.lean')

edit('III','命題33','III.33',
r'''\begin{aligned}&\Gamma_{33}\land\mathrm{Love}(h,e,t)\land\mathrm{AimToProduce}(h,v,t)\\
 &\qquad{}\land\mathrm{CreditsSelfInOtherJoy}(h,e,v,t)\vdash\mathrm{SeeksOtherLove}(h,e,t).
 \end{aligned}''',
r'命題12で愛する相手を想像する努力を得る。相手を優先すること、相手の喜びを目指すこと、その喜びに自分が原因として伴うことは区別する。相手への先行感情がないという命題29の条件をそのまま使えないので、相手の喜びを目指す箇所は、この証明では入力に残す。愛が実際に返ってきたことは示さない。 愛する相手を喜ばせようとすることは、相手がその喜びの原因を自分に求めるように働きかけることとは限らない。見返りを求めない喜ばせ方と、愛の返報を求めることを区別する。別経路 \texttt{III33Presented} では、同じ相手を喜ばせる同じ手段を目指しながら、その喜びを自分に帰してほしいという意図だけが異なる二つの場合を共通モデルで比較した。',
r'''\begin{gathered}
 \inferrule{\text{命題12と}\color{added}\text{愛する相手の像を優先する}}
 {\mathrm{Love}(h,e,t)}{\mathrm{PrioritizesBeloved}(h,e,t)}\\[.7em]
 \inferrule{\color{added}\text{相手の喜びに自分の原因の観念を伴わせる}}
 {\mathrm{PrioritizesBeloved}(h,e,t)\quad\text{相手の喜びを目指す}\quad\mathrm{CreditsSelfInOtherJoy}(h,e,v,t)}
 {\mathrm{SeeksOtherLove}(h,e,t)}
 \end{gathered}''',
'ThroughIIIEmbodied.III33','Ethica/Closed/ReciprocalImages.lean')

edit('III','命題34','III.34',
r'''\begin{aligned}
 &\Gamma_{34}\land\mathrm{ReciprocalAim}(h,e,t)\land\mathrm{StrongerDepictedLove}(y,x)\vdash\\
 &\qquad\exists j,k\,[\mathrm{SelfJoy}(h,e,j,t)\land\mathrm{SelfJoy}(h,e,k,t)
 \land\mathrm{StrongerSelfJoy}(k,j)] .
 \end{aligned}''',
r'愛が返ることを目指すという命題33の型を受け取る。想像上の好意が当の努力を助けること、その助けの大小と自己を原因と見なす喜びの大小が同順になることは別々の条件である。命題30の「実際に行った行為」を、好意を想像するだけのこの場面には流用しない。実数尺度や比例を置かない。 愛する相手が自分を喜びの原因として思い描くと想像しても、相手の喜びの増大に応じて自分の喜びが必ず増すとは限らない。命題30の自己観照は感情の向きと宛先を与えても、大きさの順序まで与えない。共通モデルの当の時刻には、愛が返ることを目指していても、喜びとして得られる事例は51だけである。同じ事例どうしを厳密に大小比較することはできない。これは二つの異なる場面で強さが等しいという主張ではない。',
r'''\begin{gathered}
 \inferrule{\color{added}\text{想像上の好意が努力を助ける}}
 {\text{相手の好意の像と、愛が返ることへの志向}}{\text{二つの助けの事例}}\\[.7em]
 \inferrule{\color{added}\text{好意の順序から助けの順序へ}}
 {\text{好意 }y\text{ が }x\text{ より大きい}\quad\text{対応する助け}}
 {\text{助けの大小}}\\[.7em]
 \inferrule{\color{added}\text{助けの順序から自己への喜びの順序へ}}
 {\text{助けの大小}\quad\text{各々の自己原因帰属つきの喜び}}
 {\mathrm{StrongerSelfJoy}(k,j)}
 \end{gathered}''',
'ThroughIIIEmbodied.III34','Ethica/Closed/AffectiveComparisons.lean')

edit('III','命題35','III.35',
r'''\begin{aligned}
 &\Gamma_{35}\land\mathrm{Love}(h,e,t)\land\mathrm{ComparableBond}(h,e,r,t)\vdash\\
 &\qquad\mathrm{Hate}(h,e,t)\land\mathrm{Hate}(h,r,t)\land\mathrm{Felt}_{-}(h,y,t).
 \end{aligned}''',
r'もとの親しい関係を求める気持ちが妨げられ、その悲しみに相手 $e$ と競争相手 $r$ の像が異なる仕方で伴う場面を扱う。愛する相手には直接の原因帰属、競争相手には連合による帰属を使う。後者への憎しみと、競争相手の喜びを思い浮かべたときの自分の悲しみは別の段階である。原文前半の命題34・28・31による努力形成はこの式の独立した証明には含めない。 愛する事物と競争相手が悲しみとともに現れても、競争相手まで同じ悲しみの原因として捉えるとは限らない。双方が想像されることから二方向の憎しみと妬みを出すには、その感情が当の原因として相手に帰されることが必要である。共通モデルでは、同じ時点に108と120がともに現前する像を持ち、悲しみ52が108へ帰属される一方、120への憎しみは成立しない。',
r'''\begin{gathered}
 \inferrule{\color{added}\text{妨げと二つの原因帰属}}
 {\text{もとの排他的な関係と、新たな同等以上の関係の像}}
 {\text{悲しみ}\quad\text{愛する相手への帰属}\quad\text{競争相手との連合}}\\[.7em]
 \inferrule{\text{命題13備考・命題15の系}}
 {\text{同じ悲しみと以上の別々の帰属}}{\mathrm{Hate}(h,e,t)\land\mathrm{Hate}(h,r,t)}\\[.7em]
 \inferrule{\text{命題23}}
 {\mathrm{Hate}(h,r,t)\quad\mathrm{DepictsJoy}(h,r,y,t)}{\mathrm{Felt}_{-}(h,y,t)}
 \end{gathered}''',
'ThroughIIIEmbodied.III35','Ethica/Closed/AffectiveComparisons.lean')

edit('III','命題36','III.36',
r'\Gamma_{36}\vdash\forall e\,[\mathrm{EarlierCircumstance}(e)\to\mathrm{AimToProduce}(h,e,t)].',
r'最初に享受した時点の同時経験と、いまの想起を区別する。各環境要素について、痕跡が働き、同時に経験された喜びが戻る場面を命題15から得て、命題28に渡す。各要素を回復したいという点までで、全要素が同時に得られることや、実際に得られたことは意味しない。 最初の喜びに居合わせた事情がすべて現在もその感情を呼び出すとは限らない。当の対象と実際に連合した事情と、その場にあっただけの事情を分ける。共通モデルの別経路では、以前の同時経験でつながった120の痕跡から喜びがよみがえり、取り戻すための選択肢を別に置いたとき、その成立を目指すところまで確認した。120はその時点に現存しておらず、108が同じ仕方で痕跡から再現したわけでもない。',
r'''\begin{gathered}
 \inferrule{\text{命題15と、そこで使う命題14}}
 {\text{過去の同時経験}\quad\text{いま働く連合}}
 {\text{当の環境要素 }e\text{ に結びつく喜び}}\\[.7em]
 \inferrule{\text{命題28}}{\text{その喜びと、環境要素 }e\text{ の現前像}}
 {\mathrm{AimToProduce}(h,e,t)}\\[.7em]
 \inferrule{\text{全称導入}}{e\text{ は適用条件を満たす任意の環境要素}}
 {\forall e\,[\mathrm{EarlierCircumstance}(e)\to\mathrm{AimToProduce}(h,e,t)]}
 \end{gathered}''',
'ThroughIIIEmbodied.III36Bundle','Ethica/Closed/AffectiveComparisons.lean')

edit('III','命題36の系','III.36c',
r'\Gamma_{36c}\land\mathrm{DestroyedImage}(h,e,x,t)\vdash\mathrm{Felt}_{-}(h,x,t).',
r'かつての環境要素 $e$ を愛するという条件をそのまま置かず、命題15に基づく想起の喜びと原因帰属から得る。次に命題19を当の環境要素に適用する。不在を発見することから、その要素の現前を除外する像が生じる条件は前提に残す。もともと享受した物と、そこに伴った要素は区別する。',
r'''\begin{gathered}
 \inferrule{\text{命題36の連合と命題13備考}}{\text{当の環境要素 }e\text{ に帰属する喜び}}{\mathrm{Love}(h,e,t)}\\[.7em]
 \inferrule{\text{命題19}}{\mathrm{Love}(h,e,t)\quad\mathrm{DestroyedImage}(h,e,x,t)}{\mathrm{Felt}_{-}(h,x,t)}
 \end{gathered}''',
'ThroughIIIEmbodied.III36c','Ethica/Closed/AffectiveComparisons.lean')

edit('III','命題37','III.37',
r'''\begin{aligned}
 &[\forall a,b\,(a<b\to I(a)<I(b))]\land[\forall u,v\,(u<v\to C(u)<C(v))]\\
 &\qquad\land a<b\vdash C(I(a))<C(I(b)).
 \end{aligned}''',
r'$I$ は感情の大きさから、影響を受ける力の大きさへの対応。$C$ はその力から努力の大きさへの対応。両方が大小を厳密に保つとき、欲望の大小も保たれる。命題7・11が示す努力や力の向きだけでは、頭打ちにならないことまで導けない。数値をいくつ増やすか、比例するかは仮定しない。 悲しみの妨げが大きくなれば取り除く必要は増すが、そのとき本人に可能な応答の力も増すとは限らない。より大きな妨げに対し、使える力が減って実際の努力が弱まる例を検査した。共通モデルで悲しみとその原因を固定し、順序の伝わり方だけを比較した。努力に上限を置けば、妨げが大きくなっても努力は同じになりうる。',
r'''\inferrule{\color{added}\text{力から努力への順序保存}}
 {\inferrule{\color{added}\text{感情から力への順序保存}}{a<b}{I(a)<I(b)}}
 {C(I(a))<C(I(b))}''',
'ThroughIIIEmbodied.III37','Ethica/Closed/AffectiveComparisons.lean')

edit('III','命題38','III.38',
r'''\begin{aligned}
 a<b&\vdash R(z,a)<R(z,b),\\
 a_{0}<b&\vdash R(z,a_{0})<R(z,b),\\
 R(z,a)&:=\operatorname{Combine}\bigl(z,\operatorname{Thwarted}(\operatorname{PriorEffort}(a))\bigr).
 \end{aligned}''',
r'外的原因 $z$ を揃える。$a_{0}$ は以前に愛さなかった場合として与える基準で、数値のゼロではない。以前の愛が完全に消えた比較として読むには、かつての愛からの努力が妨げられ、そこで生じた悲しみを元の憎しみの悲しみに合わせて比べるという対応が要る。大小の三つの接続を仮定して順序を導く。新しい悲しみが実際に生じることや、悲しみを数値として加算することは示さない。 追加の悲しみを認めても、その重なり方を定めなければ、同じ対象への憎しみが以前に愛さなかった場合より厳密に強くなるとは限らない。追加の悲しみがあっても全体の強さが飽和する例がある。共通モデルの比較では、同じ外的原因を固定しても、悲しみを加える読みと、強い方だけが残る読みとでは順序が異なる。どちらを採るかは原文の前提だけで決まらない。',
r'''\begin{gathered}
 \inferrule{\text{命題37：二つの比較の合成}}
 {a<b\quad\text{先行する努力と妨げからの悲しみが、ともに順序を保つ}}
 {\operatorname{Thwarted}(\operatorname{PriorEffort}(a))<
  \operatorname{Thwarted}(\operatorname{PriorEffort}(b))}\\[.7em]
 \inferrule{\color{added}\text{同じ外的原因での合成の順序}}
 {\text{妨げから生じる二つの悲しみの大小}\quad\text{同じ }z}
 {R(z,a)<R(z,b)}
 \end{gathered}''',
'ThroughIIIEmbodied.III38 / III38AboveBaseline','Ethica/Closed/AffectiveReversals.lean')

edit('III','命題39','III.39',
r'''\begin{aligned}
 &\Gamma_{39}\land \mathrm{AlternativeRepresented}\land p<q\vdash\\
 &\qquad\mathrm{AlternativeRepresented}\land C(I(p))<C(I(q)).
 \end{aligned}''',
r'当初の志向 $p$ と、回避できると信じる不利益に対する差し控えの志向 $q$ を、同じ比較経路に置く。後者がより強くなることは、命題37の順序保存で得る。実際に回避できること、行為が実行されたこと、同じ強さなら当初の志向が勝つことは結論しない。原文の好意側も同じ比較として読むが、どの行為に向かうかを決める一般法則は示さない。 原文の例外を、より大きな害を恐れる場合に結論を保証しないと読むなら、恐れによって必ず差し控えるという意味ではない。証明中の抑制の経路は、差し控えればその害を避けられると本人が信じることを別に用いる。 共通モデルでは、避ける選択肢を認めたうえで差し控えへの努力が勝るように置いた。実際に何をしたかはこの順序からは決まらない。',
r'\inferrule{\text{命題37}}{p<q\quad\text{同じ二つの順序保存}\quad\mathrm{AlternativeRepresented}}{\mathrm{AlternativeRepresented}\land C(I(p))<C(I(q))}',
'ThroughIIIEmbodied.III39','Ethica/Closed/AffectiveReversals.lean')

edit('III','命題40','III.40',
r'\Gamma_{40}\land\neg\mathrm{AcceptsOwnCause}(h,e,t)\land\mathrm{TakesOtherAloneAsCause}(h,e,t)\vdash\mathrm{Hate}(h,e,t).',
r'改訂命題27で、相手が自分を憎むと想像した当の観念から、自分の悲しみを得る。自分が原因だと信じないことだけでは、相手を唯一の原因と見ることにならない。相手へ原因を帰属するには、この場面の他の原因候補を退けたことと、当の反応を相手に結びつける条件が要る。命題27の類似・先行感情なしという適用条件も残る。 自分に責任がないと考えることから、その悲しみを憎んでいる相手だけに帰すとは従わない。第三者を原因と考える余地がある。原文が証明で置く「ほかに原因を想像しない」は、命題の前件より強い。共通モデルで、悲しみを自分の行為のせいだとみなす記録がないことと、その悲しみを相手120に帰さないことは両立する。不在の記録は、自分に責任がないと積極的に信じたことより弱い。',
r'''\begin{gathered}
 \inferrule{\text{命題27}}{\text{自分に向けられた憎しみを描く当の観念}}{\mathrm{Felt}_{-}(h,x,t)}\\[.7em]
 \inferrule{\text{命題13備考と}\color{added}\text{当の反応の残った原因への帰属}}
 {\mathrm{Felt}_{-}(h,x,t)\quad\text{相手だけを原因として描く}}
 {\mathrm{Hate}(h,e,t)}
 \end{gathered}''',
'ThroughIIIEmbodied.III40','Ethica/Closed/AffectiveReversals.lean')

edit('III','命題40の系1','III.40c1',
r'\mathrm{Love}(h,e,t)\land\mathrm{Hate}_{\mathrm{response}}(h,e,t)\vdash\mathrm{OpposedOnSameObject}(h,e,t).',
r'すでに愛している相手について、新たな反応で憎しみが生じた場合、命題31と同じ形で両方を保持する。ここでの憎しみは新たな反応から得られたという入力であり、すでに愛している相手に命題27の先行感情なしをそのまま適用してはいない。',
r'\inferrule{\text{命題31の対立する姿勢}}{\mathrm{Love}(h,e,t)\quad\mathrm{Hate}_{\mathrm{response}}(h,e,t)}{\mathrm{OpposedOnSameObject}(h,e,t)}',
'ThroughIIIEmbodied.III40c1','Ethica/Closed/AffectiveReversals.lean')

edit('III','命題41','III.41',
r'\Gamma_{41}\land\neg\mathrm{AcceptsOwnCause}(h,e,t)\land\mathrm{TakesOtherAloneAsCause}(h,e,t)\vdash\mathrm{Love}(h,e,t).',
r'命題40と同じ補題を使い、憎しみの像と悲しみを、好意の像と喜びに換える。相手の好意が実際に存在することや、相手が本当に喜びの原因であることは必要ない。相手を唯一の原因として捉える条件は、自分が原因だと信じないという条件とは別である。 自分から相手の愛を生じさせたと思わない場合でも、移った喜びの外的原因をその相手に帰すとは限らない。誰をその感情の原因として捉えるかは、命題40との類推の外に残る。時系列の別経路では、最初の記録で好意を示す108の像から喜び51を得て、同じ相手に帰した。自分のせいだと思わないことだけではなく、その像の当の相手に帰すという条件を使った。',
r'''\begin{gathered}
 \inferrule{\text{命題27}}{\text{自分に向けられた好意を描く当の観念}}{\mathrm{Felt}_{+}(h,x,t)}\\[.7em]
 \inferrule{\text{命題40と同じ原因帰属}}
 {\mathrm{Felt}_{+}(h,x,t)\quad\text{相手だけを原因として描く}}
 {\mathrm{Love}(h,e,t)}
 \end{gathered}''',
'ThroughIIIEmbodied.III41','Ethica/Closed/AffectiveReversals.lean')

edit('III','命題41の系','III.41c',
r'\mathrm{Hate}(h,e,t)\land\mathrm{Love}_{\mathrm{response}}(h,e,t)\vdash\mathrm{OpposedOnSameObject}(h,e,t).',
r'以前からの憎しみを保持したまま、相手からの愛の像に対して新たな愛が生じた場合を扱う。この新たな反応を既存の憎しみがある場合についても導けるかは別の問題である。愛が憎しみに勝ったことや、一方が消えたことは結論しない。',
r'\inferrule{\text{命題31の対立する姿勢}}{\mathrm{Hate}(h,e,t)\quad\mathrm{Love}_{\mathrm{response}}(h,e,t)}{\mathrm{OpposedOnSameObject}(h,e,t)}',
'ThroughIIIEmbodied.III41c','Ethica/Closed/AffectiveReversals.lean')

edit('III','命題42','III.42',
r'''\begin{aligned}
 &\Gamma_{42}\land\mathrm{GaveBenefit}_{r}(h,e,a,t)\land\mathrm{ExpectedResponse}(h,e,a,z,t)\\
 &\qquad{}\land\mathrm{JudgedUngrateful}(h,e,a,x,t)\vdash\mathrm{Felt}_{-}(h,x,t).
 \end{aligned}''',
r'恩恵 $a$、期待した相手の反応 $z$、恩知らずだと判断する像 $x$ を分ける。愛または栄誉への期待から恩恵を与えた場合に、期待した同じ反応を好むことと、判定がその反応の像を打ち消すことには、二つの条件が要る。そこから命題19を期待した反応に適用する。受け手が実際に恩知らずだったとは結論しない。 相手の感謝を期待していれば、その期待が打ち消されて悲しむという経路がある。だが名誉への期待が第三者の評価に向かう場合には、受け手の忘恩だけで期待が打ち消されるとは限らない。共通モデルでは、受け手120、恩恵106、期待された感謝の像108を分けた。当の感謝がないと本人が考えるケースで悲しみ52を得た。受け手が実際に感謝しなかったとは結論しない。',
r'''\begin{gathered}
 \inferrule{\color{added}\text{感謝の予期を好ましい像として捉える}}
 {\text{恩恵を与えた動機と、期待した反応 }z}{\mathrm{Love}(h,z,t)}\\[.7em]
 \inferrule{\color{added}\text{不感謝の判断が予期した像を退ける}}
 {\text{期待した反応 }z\quad\text{不感謝と判断した像 }x}{\mathrm{DestroyedImage}(h,z,x,t)}\\[.7em]
 \inferrule{\text{命題19}}{\mathrm{Love}(h,z,t)\quad\mathrm{DestroyedImage}(h,z,x,t)}
 {\mathrm{Felt}_{-}(h,x,t)}
 \end{gathered}''',
'ThroughIIIEmbodied.III42','Ethica/Closed/GratitudeAndConflict.lean')

edit('III','命題43','III.43',
r'''\begin{aligned}
 &\Gamma_{43}^{+}\vdash\exists a,b\,[a\ne b\land\mathrm{Felt}_{-}(h,a,t)\land\mathrm{Felt}_{-}(h,b,t)\\
 &\qquad{}\land\mathrm{Attrib}(h,e,a,t)\land\mathrm{Attrib}(h,e,b,t)],\\
 &\Gamma_{43}^{-}\land p<q\vdash\mathrm{EndsPriorInfluence}(h,e,x,t).
 \end{aligned}''',
r'憎しみが返る側では、先行する悲しみと新しい悲しみが別々の反応として同じ相手に帰属する場合を扱う。合成した憎しみが量として増えるとはまだ示していない。愛によって妨げられる側は、同じ葛藤に由来する二つの努力を比較する。大きさの順序は命題37を使うが、強い努力が先行する努力を終わらせる箇所は補完である。原文の命題40や30・29・41・26を用いる前半の導出は入力として分ける。 元の憎しみに新たな憎しみが重なりながら、全体の強さが厳密には増えない場合を検査した。愛で憎しみが絶たれうるという後半は別であり、両方向の努力の比較と勝った側が他方を消す規則を使う。共通モデルの当の時点で悲しみになりうる事例は52だけである。元の悲しみとは別の悲しみが加わる経路を、この例で検証したわけではない。強さの比較や受動の消滅については別の条件が要る。',
r'''\begin{gathered}
 \inferrule{\text{命題37}}
 {\text{同じ葛藤に関わる二つの感情と、二つの順序保存}}
 {\text{後の努力が先行する努力より大きい}}\\[.7em]
 \inferrule{\color{added}\text{同じ葛藤で強い努力が先行する努力を終わらせる}}
 {\text{当の先行する努力が続いている}\quad\text{後の努力の方が大きい}}
 {\mathrm{EndsPriorInfluence}(h,e,x,t)}
 \end{gathered}''',
'ThroughIIIEmbodied.III43AddedHatred / III43Suppressed','Ethica/Closed/GratitudeAndConflict.lean')

edit('III','命題44','III.44',
r'''\begin{aligned}
 a_{0}<a&\vdash R(z,a_{0})<R(z,a),\\
 \Gamma_{44}\land\mathrm{Hate}(h,e,s)\land\neg\mathrm{Hate}(h,e,t)
 &\vdash \mathrm{Hate}(h,e,s)\land\neg\mathrm{Hate}(h,e,t)\land\mathrm{Love}(h,e,t)\\
 &\qquad{}\land s\preccurlyeq t\land s\ne t .
 \end{aligned}''',
r'比較と移行を分ける。比較の式では同じ直接の喜びに、悲しみを取り除く努力が助けられる分を合わせ、命題38と同じ順序の議論を使う。$a_{0}$ は先行する憎しみのない基準であって、数値の零ではない。移行の式では、後の喜びを同じ相手 $e$ に帰属して愛を得る。以前の憎しみが消えたことは入力で、大小の比較から消滅を証明したものではない。 憎しみを解消して生じる安堵と、新たな愛の喜びが同じ対象に帰されても、両者が重なると愛が厳密に強くなるとは限らない。原文の比較には喜びの合成が厳密に増加する条件が要る。共通モデルには同じ相手への喜びと悲しみがともにある時点があるが、その前の記録には悲しみがない。したがって、当のモデルでは先行する憎しみが消えて愛に転じる時間順序を実現していない。',
r'''\begin{gathered}
 \inferrule{\text{命題38の基準との比較}}
 {\text{同じ直接の喜び、以前の憎しみからの努力が助けられる}}
 {R(z,a_{0})<R(z,a)}\\[.7em]
 \inferrule{\text{命題13の備考}}
 {\text{後の時点 }t\text{ の喜び}\quad\text{同じ相手 }e\text{ への原因帰属}}
 {\mathrm{Love}(h,e,t)}
 \end{gathered}''',
'ThroughIIIEmbodied.III44 / III44SameObject','Ethica/Closed/TransferredAffects.lean')

edit('III','命題45','III.45',
r'''\begin{aligned}
 &\Gamma_{45}\land\mathrm{Love}(h,e,t)\land\mathrm{DepictsReciprocatedHatred}(h,e,r,t)\\
 &\qquad\vdash\mathrm{Hate}(h,r,t).
 \end{aligned}''',
r'愛する相手 $e$ が別人 $r$ を憎み返すと描かれた状況を出発点とする。原文はこの想像に対して命題40を使うが、当の相手自身に成立する命題40の条件を観察者の想像にそのまま移さない。観察者が描く相手の悲しみと、同じ別人 $r$ の原因帰属を補えば、改訂命題22で同じ結論になる。相手が実際に憎み返したとは言わない。 ある人が愛する相手を憎んでいると想像しても、愛する相手が自らに憎まれる理由はないと考えているとは限らない。命題40のその条件がなければ、返報の憎しみから辿る原文の経路は始められない。共通モデルでは、愛する相手108の悲しみを描く像と、それを見た本人の悲しみ52は揃う。しかし、その像の原因を第三者120に帰すとは限らない。',
r'''\begin{gathered}
 \inferrule{\color{added}\text{相手の憎しみから観察者の描く悲しみへ}}
 {\mathrm{DepictsReciprocatedHatred}(h,e,r,t)}{\mathrm{DepictsSadness}(h,e,x,t)}\\[.7em]
 \inferrule{\text{命題22と}\color{added}\text{観察者の像に同じ原因を移す}}
 {\mathrm{Love}(h,e,t)\quad\mathrm{DepictsSadness}(h,e,x,t)\quad\text{別人 }r\text{ への帰属}}
 {\mathrm{Hate}(h,r,t)}
 \end{gathered}''',
'ThroughIIIEmbodied.III45','Ethica/Closed/TransferredAffects.lean')

edit('III','命題46','III.46',
r'''\begin{aligned}
 \Gamma_{46}\vdash{}&\mathrm{Orientation}_{k}(h,e,t)\land\\
 &\forall z\,[\mathrm{RepMember}(z,f)\land\mathrm{Imagines}(h,z,t)
 \to\mathrm{Orientation}_{k}(h,z,t)] .
 \end{aligned}''',
r'分類名 $f$ が同じ特徴として使われるという条件から命題16を直接用いる。感情が移る先は、当人が同じ分類に属するものとして想像する人である。実際の国籍・所属を原因として認定するものでも、当人が想像していない人すべてに同時に感情が生じるという主張でもない。 ある人の属する集団の名が感情に結びついても、その名が同じ集団の一人ひとりを想像したときに同じ連合を起こすとは限らない。集団名を知ることと、その名が個々の成員への感情を発動させることを分ける。共通モデルで、同じラベル53のもとで描いた二つの対象へ喜びが帰される例を得た。ラベルによる連合であって、その集団名そのものを喜びの作用因とするわけではない。',
r'''\begin{gathered}
 \inferrule{\text{命題15の系}}{\text{最初の当人 }e\text{ と感情の連合}}{\mathrm{Orientation}_{k}(h,e,t)}\\[.7em]
 \inferrule{\text{命題16と}\color{added}\text{同じ分類名が手がかりになる}}
 {\text{同じ }f\text{ に属するものとして }z\text{ を想像}}
 {\mathrm{Orientation}_{k}(h,z,t)}
 \end{gathered}''',
'ThroughIIIEmbodied.III46','Ethica/Closed/TransferredAffects.lean')

edit('III','命題47','III.47',
r'\Gamma_{47}\land\mathrm{Felt}_{+}(h,x,t)\vdash\exists z\,[x\ne z\land\mathrm{Felt}_{+}(h,x,t)\land\mathrm{Felt}_{-}(h,z,t)].',
r'対象の損失を想像した喜び $x$ を所与とし、似た相手の悲しみを描いた像から、命題27の模倣を適用できる場合に悲しみ $z$ が生じる。同じ時点の両感情は同じ反応ではない。ただし既存の憎しみのある場面に、命題27の先行感情なしをどう両立させるかは、式の条件のまま残る。備考の記憶による別証明はここでは扱わない。 命題27が悲しみの移行を与えるのは似た他者についてである。憎む事物が自分と似ていることは命題の前件に含まれず、少なくともこの経路ではあらゆる憎む対象について悲しみが伴うことを示せない。備考の別経路は別に点検する。共通モデルでは喜び51と悲しみ52が別の事例として同じ時点にある。他方で相手108について先行する愛があるため、この悲しみを命題27の先行感情のない場合の模倣として導いたわけではない。',
r'''\begin{gathered}
 \inferrule{\text{命題27}}
 {\text{似た相手の悲しみの像と、模倣の適用条件}}{\exists z\,\mathrm{Felt}_{-}(h,z,t)}\\[.7em]
 \inferrule{\text{同じ反応の喜びと悲しみは排反}}
 {\mathrm{Felt}_{+}(h,x,t)\quad\mathrm{Felt}_{-}(h,z,t)}
 {x\ne z\land\mathrm{Felt}_{+}(h,x,t)\land\mathrm{Felt}_{-}(h,z,t)}
 \end{gathered}''',
'ThroughIIIEmbodied.III47','Ethica/Closed/TransferredAffects.lean')

edit('III','命題48','III.48',
r'''\begin{aligned}
 &\neg\mathrm{Attrib}(h,e,x,t)\vdash\neg\mathrm{DirectedThroughResponse}_{k}(h,e,x,t),\\
 &(\forall x\,\neg\mathrm{Attrib}(h,e,x,t))\vdash\neg\mathrm{Orientation}_{k}(h,e,t),\\
 &\Gamma_{48}\land q_{1}<q_{0}\vdash S_{h,e,x,t}(q_{1})<S_{h,e,x,t}(q_{0}).
 \end{aligned}''',
r'当の喜び・悲しみ $x$ を相手 $e$ に帰属させなくなると、その反応による愛憎は定義から消える。別の反応も含めて相手への愛憎が消えるには、すべての帰属がないことを示す必要がある。残る感情の総量は変えずに原因としての割り当てだけを減らすと、相手への愛憎の大きさも減る、という最後の比較は定義だけでは出ない。共通モデルでは、同じ喜び51を保って120への帰属分を減らし、別の原因への帰属分を増やす比較を検証した。減るのは120に向けられた分であり、喜びそのものの消滅を示さない。',
r'''\begin{gathered}
 \inferrule{\text{命題13の備考：外部原因を伴う感情}}
 {\neg\mathrm{Attrib}(h,e,x,t)}
 {\neg\mathrm{DirectedThroughResponse}_{k}(h,e,x,t)}\\[.7em]
 \inferrule{\color{added}\text{帰属の順序が対象への感情に残る}}
 {q_{1}<q_{0}\quad\text{同じ反応 }x\text{ を固定}}
 {S_{h,e,x,t}(q_{1})<S_{h,e,x,t}(q_{0})}
 \end{gathered}''',
'ThroughIIIEmbodied.III48 / III48AllRoutes / III48Partial','Ethica/Closed/AttributionAndVariation.lean')

edit('III','命題49','III.49',
r'''\begin{aligned}
 &\Gamma_{49}\land\mathrm{ImaginedFree}(h,e,x,t)\land\mathrm{ImaginedDetermined}(h,e,x,t)\\
 &\qquad\vdash S_{h,e,x,t}(q_{\mathrm{determined}})<S_{h,e,x,t}(q_{\mathrm{free}}).
 \end{aligned}''',
r'実際に自由であるという話ではない。同じ対象と感情を固定し、対象を自由な原因と見る説明と、別の原因にも定められたものと見る説明を比較する。第一部定義7だけでは前者がより強い原因帰属を受けるとはいえない。その大小を補えば、命題48の部分的な比較をそのまま使える。 複数の原因が想像されるということだけでは、同じ対象への感情が必ず弱くなるとは限らない。命題48を使うには、ほかの原因を考えることで当の対象への原因帰属が実際に減るという条件が要る。 共通モデルでは、対象120について同じ喜びを保って原因帰属を再配分した場合の比較を検証した。二つの説明名からその配分は出ない。',
r'''\begin{gathered}
 \inferrule{\color{added}\text{他の原因との分担が帰属を減らす}}
 {\text{自由と必然という二つの想像}}
 {q_{\mathrm{determined}}<q_{\mathrm{free}}}\\[.7em]
 \inferrule{\text{命題48の部分比較}}
 {q_{\mathrm{determined}}<q_{\mathrm{free}}\quad\text{同じ感情 }x}
 {S_{h,e,x,t}(q_{\mathrm{determined}})<S_{h,e,x,t}(q_{\mathrm{free}})}
 \end{gathered}''',
'ThroughIIIEmbodied.III49','Ethica/Closed/AttributionAndVariation.lean')

edit('III','命題50','III.50',
r'''\begin{aligned}
 \Gamma_{50}\vdash{}&\mathrm{HopeOrFear}_{k}(h,y,i,t,r)\land
 \mathrm{Elicits}(h,e,y,t)\\
 &{}\land\neg\mathrm{EffCause}(e,y)\land\mathrm{CoreAffect}(h,i,t,r)=y .
 \end{aligned}''',
r'喜び・悲しみを偶然に呼び起こすことは命題15から得る。そこに、過去または未来として位置づけられた当の像、結果についての疑い、感情の不安定さがそろうときにだけ、希望または恐れと呼ぶ。任意の対象にそのような連合を作れることや、希望と恐れが必ず同時に生じることはこの証明に含まない。 偶然に喜びや悲しみを起こす手がかりを得ても、不確かな結果を想像するところまでは出ない。命題15の経路を希望・恐れに移すには、不確かさが当の連合にも伴う条件が要る。 共通モデルで同じ偶然の手がかりと同じ未来の像を保ったまま、結果が未決の読みと未決でない読みを区別した。未来を指すだけでは希望にならない。',
r'''\begin{gathered}
 \inferrule{\text{命題15}}{\text{先行する同時経験と、同じ手がかりの今の再生}}
 {\mathrm{Felt}_{k}(h,y,t)\quad\mathrm{Elicits}(h,e,y,t)\quad\neg\mathrm{EffCause}(e,y)}\\[.7em]
 \inferrule{\text{命題18の備考2：希望と恐れの区別}}
 {\mathrm{Felt}_{k}(h,y,t)\quad\text{当の時点指定と疑い・不安定さ}}
 {\mathrm{HopeOrFear}_{k}(h,y,i,t,r)}
 \end{gathered}''',
'ThroughIIIEmbodied.III50','Ethica/Closed/AttributionAndVariation.lean')

edit('III','命題51','III.51',
r'''\begin{aligned}
 \Gamma_{51}\vdash{}&
 h\ne j\land\exists i,k,v,w\,[\mathrm{Here}(h,e,i,t)\land\mathrm{Here}(j,e,k,t)\\
 &\qquad\land\mathrm{Kind}(i,h,t,v)\land\mathrm{Kind}(k,j,t,w)\land v\ne w],\\
 \Gamma_{51}\vdash{}&
 t\ne u\land\exists i,k,v,w\,[\mathrm{Here}(h,e,i,t)\land\mathrm{Here}(h,e,k,u)\\
 &\qquad\land\mathrm{Kind}(i,h,t,v)\land\mathrm{Kind}(k,h,u,w)\land v\ne w].
 \end{aligned}''',
r'同じ物体 $e$ を固定し、同時点の二人と、別時点の一人を比較する。どちらにも第二部命題17を使って実際の変状を表す観念を得る。身体の状態に違いがあるだけでは感情の違いを保証しない。原文が示唆する比較を実現する身体の対照と、その対照が当の物体への反応に出る条件を明示する。 公理1を、それぞれの時点で実際に異なる受容状態が同じ外物に対し異なる変状を生みうるという読みで使えば、二人の場合と一人の異時点の場合を同じ経路で扱える。どの外物でも違う反応を生むという逆の全称化はしない。 集計表で用いる基準モデルには一人しかいない。二人を置いた別の拡張例でも、同じ有限な外物から両者の身体への直接の作用は実現しない。その外物を共通の上流とする経路なら作れるが、そこから反応の違いは出ず、身体の対照を反応に結びつける条件はなお必要である。',
r'''\begin{gathered}
 \inferrule{\text{第二部命題17}}
 {\text{同じ外物 }e\text{ との二つの身体の経験}}
 {\text{それぞれの変状を表す当の観念 }i,k}\\[.7em]
 \inferrule{\color{added}\text{身体の対照が感情にも現れる}}
 {\text{身体の対照}\quad\text{当の観念 }i,k}
 {\text{反応の種類 }v,w\text{ が異なる}}
 \end{gathered}''',
'ThroughIIIEmbodied.III51Both','Ethica/Closed/AttributionAndVariation.lean')

edit('III','命題52','III.52',
r'\Gamma_{52}\land\mathrm{ImaginesUniqueFeature}(h,z,t)\vdash\mathrm{Recalls}(h,d,t)\land\mathrm{Span}(h,e,t)<\mathrm{Span}(h,z,t).',
r'同時に経験した別の物 $d$ を思い出すところまでは第二部命題18で得る。しかし、思い出すことと注意が移ることは別であり、さらに移ったときに固有の特徴に留まる場合より観想が短いとする条件が要る。「多数に共通する特徴しかない」場合が既存の同時経験に必ず入ることは、この式では示していない。 別の対象を思い出すことから、元の対象を早く見なくなるとは限らない。同時に両方を思い浮かべ、元の対象を見る時間が短くならない場合がある。注意の切り替えと、注視の終了を分ける。 共通モデルで実際に108を想起する経路を使い、観想時間が等しい割当てと両立することを確認した。観測した時間を推定したわけではない。',
r'''\begin{gathered}
 \inferrule{\text{第二部命題18}}{\text{他の物との同時経験と痕跡の再生}}{\mathrm{Recalls}(h,d,t)}\\[.7em]
 \inferrule{\color{added}\text{想起が注意を別の対象へ移す}}
 {\mathrm{Recalls}(h,d,t)\quad d\ne e}{\mathrm{SwitchesFrom}(h,e,d,t)}\\[.7em]
 \inferrule{\color{added}\text{注意の移動と観想時間の比較}}
 {\mathrm{SwitchesFrom}(h,e,d,t)\quad\mathrm{ImaginesUniqueFeature}(h,z,t)}
 {\mathrm{Span}(h,e,t)<\mathrm{Span}(h,z,t)}
 \end{gathered}''',
'ThroughIIIEmbodied.III52','Ethica/Closed/AttributionAndVariation.lean')

edit('III','命題53','III.53',
r'''\begin{aligned}
 \Gamma_{53}\land\mathrm{Clearer}(p,o)\vdash\exists x,y\,[&
 \mathrm{FromContemplation}(h,o,x,t)\land\mathrm{FromContemplation}(h,p,y,t)\\
 &{}\land\mathrm{Felt}_{+}(h,x,t)\land\mathrm{Felt}_{+}(h,y,t)\land\mathrm{StrongerJoy}(y,x)] .
 \end{aligned}''',
r'自己への認識は第二部命題23を使って、当の身体の変状から得る。自分の力を観想することが力の増進と喜びをもたらすという箇所は原文でも仮定される。さらにはっきり想像するほど喜びが大きいという順序も別に置く。観念が明晰になることと喜びが大きくなることを同じ定義で済ませない。 自分の能力をより区別して把握することは、能力が実際に増すこととは別である。能力が同じまま自分について明晰に認識できる場合、明晰さだけから喜びへの移行やその強さは出ない。 共通モデルでは身体変状を通じて自分を知るが、同一時点の喜びの記録は一つである。別々の喜びを要する強さの比較はその記録からは出ない。',
r'''\begin{gathered}
 \inferrule{\text{第二部命題23}}{\text{同じ身体の変状 }o,p}{\mathrm{KnowsSelf}(h)}\\[.7em]
 \inferrule{\color{added}\text{自己の力を観想すると喜びが生じる}}
 {\mathrm{KnowsSelf}(h)\quad\text{当の自己の力への観想}}
 {\mathrm{Felt}_{+}(h,x,t)\quad\mathrm{Felt}_{+}(h,y,t)}\\[.7em]
 \inferrule{\color{added}\text{明晰さの順序が喜びに残る}}
 {\mathrm{Clearer}(p,o)\quad\text{対応する二つの喜び}}{\mathrm{StrongerJoy}(y,x)}
 \end{gathered}''',
'ThroughIIIEmbodied.III53','Ethica/Closed/SelfContemplation.lean')

edit('III','命題54','III.54',
r'\Gamma_{54}\land\mathrm{TriesQuaOwnNature}(h,x,t)\vdash\mathrm{AffirmsOwnPower}(h,x,t).',
r'命題7で努力と現実的な本質の作用範囲が一致することを使う。その範囲で当人が想像しようとするものを、自己の力を肯定するものとして結びつける条件を置く。外からの原因で実際に思い浮かべる像がすべて肯定的だという結論ではない。 本質が自分の能力を肯定することから、精神が想像しようとする像がすべてその能力を肯定するとは限らない。存続を支える手段として、今は乗り越えられない障害をあえて思い描くことも、前の条件だけでは排除できない。 共通モデルの実際の自己保存の働き106は、同時に思い浮かべる対象108とは異なる。努力の結果と像の内容を同じ変数に置き換えない。',
r'\inferrule{\color{added}\text{自己の本性からの努力には力の肯定がある}}{\text{命題7の作用の同じ範囲}\quad\mathrm{TriesQuaOwnNature}(h,x,t)}{\mathrm{AffirmsOwnPower}(h,x,t)}',
'ThroughIIIEmbodied.III54','Ethica/Closed/SelfContemplation.lean')

edit('III','命題55','III.55',
r'''\begin{aligned}
 &\Gamma_{55}\land\mathrm{ImagesImpotence}(h,y,t)\vdash\exists x\,[\\
 &\qquad \mathrm{TriesQuaOwnNature}(h,x,t)\land\mathrm{AffirmsOwnPower}(h,x,t)\\
 &\qquad{}\land\mathrm{BlocksOwnEffort}(h,x,y,t)\land\mathrm{Felt}_{-}(h,y,t)] .
 \end{aligned}''',
r'無力の像 $y$ から、当人が別のもの $x$ を想像しようとして妨げられている場合を取り出す。命題54が肯定をいうのは試みの対象 $x$ であり、実際に生じる無力の像 $y$ ではない。その妨げを悲しみとして分類する条件で結論する。 能力がないと想像した方面が、現に本人が実現しようとする目標と同じとは限らない。同じ努力が妨げられていることまで示されれば、定義に従い悲しみへ移れる。 共通モデルでは能動106と、期待した感謝がないと想像して生じる悲しみ52が両立するが、その悲しみが当の能動を妨げたことまでは示さない。',
r'''\begin{gathered}
 \inferrule{\color{added}\text{無力の像から妨げられた努力を取り出す}}
 {\mathrm{ImagesImpotence}(h,y,t)}
 {\exists x\,[\mathrm{TriesQuaOwnNature}(h,x,t)\land\mathrm{BlocksOwnEffort}(h,x,y,t)]}\\[.7em]
 \inferrule{\text{命題54と}\color{added}\text{肯定する努力の妨げを悲しみとする}}
 {\mathrm{AffirmsOwnPower}(h,x,t)\quad\mathrm{BlocksOwnEffort}(h,x,y,t)}
 {\mathrm{Felt}_{-}(h,y,t)}
 \end{gathered}''',
'ThroughIIIEmbodied.III55','Ethica/Closed/SelfContemplation.lean')

edit('III','命題56','III.56',
r'''\begin{aligned}
 \Gamma_{56}\vdash{}&
 [\forall a,b,\ g(a)=g(b)\to a=b]\\
 &{}\land[\forall r,\ \exists a,\ g(a)=r] .
 \end{aligned}''',
r'同じ種類の感情から原因となる対象の種類を取り出せることと、扱う範囲に対応しない感情の種類がないことを分ける。この二条件のもとでは、対象の種類と感情の種類の対応 $g$ は一対一で尽くされる。第二部命題16・17の、像が外物の本性を含むという主張だけでは復元も網羅も出ない。対象が違っても同じ分類に入る反例を確認した。欲望や複合感情への拡張は型の適用範囲を別に正当化する必要がある。 感情の観念が異なる対象の性質を含むことと、感情の種類が対象だけで決まることは別である。別の外物が同じ種類の感情を起こす場合と、同じ外物でも身体の状態が違えば別の反応になる場合を分けた。 共通モデルでは同じ一回の喜びが異なる二つの対象に帰属する。帰属先の違いから反応が別だとはいえない。この検査は感情の種類の総数を数えるものではない。',
r'''\begin{gathered}
 \inferrule{\color{added}\text{感情の種類から対象の種類を復元}}
 {g(a)=g(b)\quad c(g(a))=a\quad c(g(b))=b}{a=b}\\[.7em]
 \inferrule{\color{added}\text{範囲内の感情を網羅}}
 {g(c(r))=r}{\exists a,\ g(a)=r}
 \end{gathered}''',
'ThroughIIIEmbodied.III56','Ethica/Closed/ActiveAffectAudit.lean')

edit('III','命題57','III.57',
r'\Gamma_{57}\vdash\mathrm{EssenceMark}(h)\ne\mathrm{EssenceMark}(j)\leftrightarrow\mathrm{ResponseMark}_{k,t}(h)\ne\mathrm{ResponseMark}_{k,t}(j).',
r'条件を揃えて比較し、本質に由来する標識を保つ反応について、その標識の区別が反応の区別に対応することを示す。原文の「異なるだけ異なる」は、距離や大きさが等しいと読むこともできるが、ここでは証明していない。本質の作用範囲や努力の増減から標識の復元までが得られるとは置かない。 個体の本性が感情の説明に含まれることと、観察できる感情の違いが個体の本性の違いに比例することは別である。能力が異なる二人でも、共通の上限に達すると同じ応答が出る。完全な本性を記述する読みまでは退けない。 共通モデルには一人のうちに異なる二反応があるが、人間が二人いないので、異なる人の本質と反応を比較する経路には使えない。',
r'''\begin{gathered}
 \inferrule{\color{added}\text{反応から本質の標識を復元}}
 {\mathrm{ResponseMark}_{k,t}(h)=\mathrm{ResponseMark}_{k,t}(j)}
 {\mathrm{EssenceMark}(h)=\mathrm{EssenceMark}(j)}\\[.7em]
 \inferrule{\color{added}\text{同じ条件なら同じ本質標識に同じ反応標識}}
 {\mathrm{EssenceMark}(h)=\mathrm{EssenceMark}(j)}
 {\mathrm{ResponseMark}_{k,t}(h)=\mathrm{ResponseMark}_{k,t}(j)}
 \end{gathered}''',
'ThroughIIIEmbodied.III57','Ethica/Closed/ActiveAffectAudit.lean')

edit('III','命題58','III.58',
r'''\begin{aligned}
 \Gamma_{58}\vdash{}&
 [\exists x,\ \mathrm{Acts}(h,x)\land\mathrm{Felt}_{+}(h,x,t)]\\
 &{}\land[\exists z,\ \mathrm{Acts}(h,z)\land\mathrm{Desire}(h,z,t)] .
 \end{aligned}''',
r'当人に知覚される真の観念とその反省を第二部命題43から、十全な原因に由来する作用を命題1から得る。反省が関与する当の自己観想を取り、その喜びを同じ作用の能動性に結びつけるには補完が要る。欲望には命題6の自己保存の努力を用いる。十全な観念が少なくとも一つ実在することは条件として残し、当人のすべての喜び・欲望を能動とはしない。 十全に認識するかぎりでの努力を欲望と呼ぶなら、能動的な欲望の経路は成り立つ。これと別に、自己観照の喜びがあることから、その喜びそのものが十全な認識に由来する同じ能動だと同定するには追加の確認が要る。 共通モデルで十全な観念に由来する能動106は、同じ時点に記録された喜びでも欲望の対象でもない。これらを結ぶ経路は別に要る。',
r'''\begin{gathered}
 \inferrule{\text{第二部命題43・本部命題1}}
 {\text{当人に知覚される真の観念 }i}
 {\text{同じ観念の反省 }j\quad\text{十全な }i\text{ の能動的な作用}}\\[.7em]
 \inferrule{\text{命題53の喜びの条件と}\color{added}\text{反省と能動的な喜びの接続}}
 {\text{当の観念の反省}\quad\text{それに関係する自己の観想}}
 {\exists x\,[\mathrm{Acts}(h,x)\land\mathrm{Felt}_{+}(h,x,t)]}\\[.7em]
 \inferrule{\text{命題6と}\color{added}\text{能動の努力から欲望へ}}
 {\text{自己保存の努力と当の観念の能動的な作用}}
 {\exists z\,[\mathrm{Acts}(h,z)\land\mathrm{Desire}(h,z,t)]}
 \end{gathered}''',
'ThroughIIIEmbodied.III58','Ethica/Closed/ActiveAffectAudit.lean')

edit('III','命題59','III.59',
r'\Gamma_{59}\land\mathrm{Acts}(h,x)\land\mathrm{Classified}_{k}(h,x,t)\vdash k=\mathrm{Joy}\lor k=\mathrm{Desire}.',
r'同じ作用 $x$ が悲しみなら、その作用を受動として扱うという条件を置く。命題1で用いる同一作用・同一範囲の能動と受動の排反を適用すると、能動である作用に悲しみを数えられない。この結論は、別々の作用について同じ人が同時に能動でも受動でもありうることを否定しない。 思惟力が減ることだけでは、その減少が当の精神の本性から十全に説明できないとは従わない。悲しみが能動に属さないと言うには、力の減少を伴う同じ変化には当の精神だけで十分な原因になれないことを示す必要がある。 共通モデルで確認済みの受動5と悲しみ52は別である。受動の例が一つあることだけでは、当の悲しみが受動だとはいえない。',
r'''\begin{gathered}
 \inferrule{\color{added}\text{当の悲しみは当の受動}}
 {\mathrm{Felt}_{-}(h,x,t)}{\mathrm{Suffers}(h,x)}\\[.7em]
 \inferrule{\text{同じ作用の能動・受動の排反}}
 {\mathrm{Acts}(h,x)\quad\mathrm{Suffers}(h,x)}{\bot}\\[.7em]
 \inferrule{\text{三種の分類から悲しみを除外}}
 {\mathrm{Acts}(h,x)\quad\mathrm{Classified}_{k}(h,x,t)}
 {k=\mathrm{Joy}\lor k=\mathrm{Desire}}
 \end{gathered}''',
'ThroughIIIEmbodied.III59','Ethica/Closed/ActiveAffectAudit.lean')

edit('III','命題4','III.4',
r'E(x)\land\mathrm{Destroys}(c,x)\vdash\neg\mathrm{RemainsWithin}(c,x). 現在の定義に本質の否定がないことは、内部にある過程から将来の消滅への移行がないことと同じではない。「内」を当の本質だけによる説明に限る強い読みと、現在その内部にある過程全般を含む読みを区別する。',
r'現に存在する事物を破壊するものが当の事物の本性の内にとどまらない、という形にする。否定するのはこの内在的な破壊であって、事物が外から破壊されることではない。定義の肯定から内在的な破壊の排除へ移る条件を明示する。',
r'\inferrule{\color{added}\text{本性を肯定する定義と内在的な破壊は両立しない}}{E(x)\quad\mathrm{Destroys}(c,x)}{\neg\mathrm{RemainsWithin}(c,x)}',
'ThroughIIIPersistence.III04','Ethica/Closed/Persistence.lean')

edit('III','命題5','III.5',
r'\mathrm{Destroys}(x,y)\vdash\neg\exists b,\mathrm{CooccursInBearer}(x,y,b).',
r'一方が他方を破壊するという点において、同じ担い手を内部から破壊することになるという条件を置く。命題4でその担い手の内部からの破壊を退ける。別々の担い手が存在しない、または両者が時間的に並存できないという意味ではない。',
r'\inferrule{\text{命題4と}\color{added}\text{同じ担い手における内部からの破壊}}{\mathrm{Destroys}(x,y)\quad\text{共通の担い手を仮定}}{\bot}',
'ThroughIIIPersistence.III05','Ethica/Closed/Persistence.lean')

edit('III','命題6','III.6',
r'\mathrm{FiniteDeterminate}(x)\vdash\mathrm{TendsToPersist}(x).',
r'原文の論証が属性を一定の仕方で表すものとして扱う、有限で定まった個物を取る。神でないことは局所の前提にせず、第一部命題8の無限性から得る。破壊に対立することから存続への積極的な努力に移るところは補完で、実際に存続できることを結論しない。',
r'''\begin{gathered}
 \inferrule{\text{第一部命題8・命題25の系}}{\mathrm{FiniteDeterminate}(x)}{\text{神でない個物と、その属性の一定の表現}}\\[.7em]
 \inferrule{\text{第一部命題34と本部命題4・5、}\color{added}\text{存続への努力}}
 {\text{個物の力と、破壊するものへの対立}}{\mathrm{TendsToPersist}(x)}
 \end{gathered}''',
'ThroughIIIPersistence.III06','Ethica/Closed/Persistence.lean')

edit('III','命題7','III.7',
r'''\begin{aligned}
 \mathrm{FiniteDeterminate}(x)\vdash{}&
 [\forall y\,(\mathrm{EffectOfActualEssence}(x,y)\leftrightarrow\mathrm{EffectOfPersistence}(x,y))]\\
 &{}\land[\exists y\,(\mathrm{EffectOfActualEssence}(x,y)\land\mathrm{EffectOfPersistence}(x,y))].
 \end{aligned}''',
r'同じ個物について、現実的本質による作用と存続の努力による作用の範囲が一致するという読みである。第一部命題29の同じ秩序における作用の不変性を用い、第一部命題36で両方に入る作用を確保する。本質と努力を別々に数値化して等しいことを示したものではない。',
r'''\begin{gathered}
 \inferrule{\text{命題6、第一部命題29と}\color{added}\text{現実的本質と存続の作用の接続}}
 {\mathrm{FiniteDeterminate}(x)\quad\text{同じ秩序での作用}}
 {\forall y\,[\mathrm{EffectOfActualEssence}(x,y)\leftrightarrow\mathrm{EffectOfPersistence}(x,y)]}\\[.7em]
 \inferrule{\text{第一部命題36}}
 {\text{作用範囲の一致と、実際に従う作用}}{\text{両方に属する作用がある}}
 \end{gathered}''',
'ThroughIIIPersistence.III07','Ethica/Closed/Persistence.lean')

edit('III','命題8','III.8',
r'''\begin{aligned}
 \mathrm{FiniteDeterminate}(x)\vdash{}&
 [\forall t\,\neg\mathrm{IntrinsicEnd}(x,t)]\\
 &{}\land[\forall w,t,v\,(\mathrm{Case}(w)\land t\preccurlyeq v\land E_{w,t}(x)\\
 &\qquad\land\neg\mathrm{ExternalDestroyerBy}(x,v)\to E_{w,v}(x))].
 \end{aligned}''',
r'努力の終わる時点が本性だけで決まらないことと、当の外的な破壊がない場合の持続を分ける。内在的な終端には内部からの破壊が要ると置き、命題4と矛盾することを示す。後の不在には破壊原因を要するという条件を使うが、いかなる時点までも現実に生きるという意味ではない。',
r'''\begin{gathered}
 \inferrule{\text{命題6・4と}\color{added}\text{内在的な終端には内部からの破壊が要る}}
 {\mathrm{FiniteDeterminate}(x)\quad\text{内在的な終端を仮定}}{\bot}\\[.7em]
 \inferrule{\text{命題4と}\color{added}\text{後の不在には破壊原因が要る}}
 {\text{先行時点の存在、外部の破壊原因なし}}{\text{後の時点にも存在する}}
 \end{gathered}''',
'ThroughIIIPersistence.III08','Ethica/Closed/Persistence.lean')

edit('IV','命題1','IV.1',
r'\mathrm{FalseJudgment}(i,h)\to\forall p\,(\mathrm{PositiveIn}(p,i)\to\neg\mathrm{ErasedByTruthAsSuch}(h,i,p))',
'真偽と、観念の積極的な内容が残るかどうかは別である。第二部命題35は命題33を使って積極的な誤りを排し、命題32は同じ観念を神に関係づけるときの真を与える。その真による消失が、同じ内容の内的な自己破壊に当たるという一歩は補完である。誤判断が訂正されないという意味ではない。 積極的な内容を別の観念が変えることと、同じ観念が真であるというだけで自分自身を消すことを分ける。第三部命題4で排除できるのは後者であり、証明が後者を扱うことを示すには「真であるかぎりで」の原因を同定する必要がある。命題1備考の別の像による排除は、その同定に代わらない。',
r'''\begin{gathered}
\inferrule{\text{第二部命題35（命題33を使用）}}{\mathrm{FalseJudgment}(i,h)}{\mathrm{Incomplete}(i,h)}\\[.6em]
\inferrule{\text{第二部命題32}}{\inferrule{\color{added}\text{積極的内容の神的範囲}}{\mathrm{Incomplete}(i,h)\quad\mathrm{PositiveIn}(p,i)}{\mathrm{FullInGod}(i)}}{\mathrm{True}(i)}\\[.6em]
\inferrule{\text{第三部命題4}}{\inferrule{\color{added}\text{同一内容の内部からの破壊}}{\mathrm{True}(i)\quad \mathrm{PositiveIn}(p,i)quad[\mathrm{ErasedByTruthAsSuch}(h,i,p)]}{E(p)\quad\mathrm{Destroys}(p,p)\quad\mathrm{Within}(p,p)}}{\bot}
\end{gathered}''','ThroughIIIAgency.IV01','Ethica/Closed/PassivityFoundations.lean')

edit('IV','命題2','IV.2',
r'''\begin{aligned}\mathrm{Human}(h)\land\mathrm{Suffers}(h,e)\to{}&
   [\mathrm{In}(e,h)\lor\mathrm{Follows}(h,e)]\\
 &{}\land\mathrm{NaturalPart}(h)\land\mathrm{NotAloneAt}(h,e).
\end{aligned}''',
'第三部定義1・2から、その同じ作用の部分原因だと分かる。自分の本性だけでは作用を説明できないことから、他を抜きにその作用のかぎりで人間を考えられないことへの移行は補完である。人間が自然の部分であるだけで、特定の受動が必ず起きるとは言わない。 受動であるなら、本人は当の作用の部分原因にとどまり、本人の本性だけではその作用を説明できない。説明の対象を同じ作用に限定すれば定義からこの部分は従う。人間の本性全体についての主張にはしない。',
r'''\begin{gathered}
\inferrule{\text{第三部定義1・2}}{\mathrm{Suffers}(h,e)}{\mathrm{Contributes}(h,e)\land\neg\mathrm{Sufficient}(h,e)}\\[.6em]
\inferrule{\color{added}\text{作用に限った概念上の依存}}{\mathrm{Human}(h)\quad\mathrm{Contributes}(h,e)\quad\neg\mathrm{Sufficient}(h,e)}{\mathrm{NaturalPart}(h)\land\mathrm{NotAloneAt}(h,e)}
\end{gathered}''','ThroughIIIAgency.IV02','Ethica/Closed/PassivityFoundations.lean')

edit('IV','命題3','IV.3',
r'''\begin{aligned}
\mathrm{Sing}(x)\to{}&
 [\exists y\,(\mathrm{Sing}(y)\land y\ne x\land x\prec y\land D_{\rm can}(y,x))]\\
 &{}\land\forall y\bigl([\mathrm{Sing}(y)\land(y=x\lor x\prec y)]\to{}\\
 &\hspace{12mm}\exists z\,(\mathrm{Sing}(z)\land y\prec z\land x\prec z\land D_{\rm can}(z,y))\bigr).
\end{aligned}''',
r'原文の「A、次にB、以下際限なく」を、各段階にさらに強い項があるという形で証明する。$\prec$ は数を割り当てない強さの比較で、非反射性と推移性を明示する。$D_{\rm can}$ は実際の破壊ではなく破壊できること。後続のどの項も最初の個物を直接破壊できるとは結論しない。 第四部公理を繰り返せば、さらに強い個物が尽きないという意味での「無限に上回る」は得られる。これは数値尺度で上限がないという意味ではない。上限のある尺度にも、どこで止めてもさらに強い値を置ける。',
r'''\begin{gathered}
\inferrule{\text{第四部公理と比較の非反射性}}{\mathrm{Sing}(x)}{\exists y\,(\mathrm{Sing}(y)\land y\ne x\land x\prec y\land D_{\rm can}(y,x))}\\[.6em]
\inferrule{\text{等号置換または比較の推移性}}{y=x\lor x\prec y\quad
 \inferrule{\text{第四部公理}}{\mathrm{Sing}(y)}{\mathrm{Sing}(z)\land y\prec z\land D_{\rm can}(z,y)}}{x\prec z}
\end{gathered}''','ThroughIIIAgency.IV03','Ethica/Closed/PassivityFoundations.lean')

edit('IV','命題4','IV.4',
r'''\begin{aligned}
 &\mathrm{Human}(h)\land\mathrm{FiniteDeterminate}(h)\land \mathrm{Sing}(h)\land G(g)\land \mathrm{Produces}(g,h)\\
 &\hspace{12mm}\to \mathrm{NaturalPart}(h)\land\neg\mathrm{SoleChangesPossible}(h).
\end{aligned}''',
r'神が同じ人間を保存することと、人間の自己保存の力が神の力の有限な表現であることを分ける。後者は補完を置く。自分の本性による変化しかありえないと仮定した後、有限な自己の力だけで永久保存される場合と、無限な自然の力による場合を別々に退ける。命題3は実際の破壊ではなく破壊できる外因を与える。命題21を用いるには、人間の観念のもとで導かれるとした全秩序を、当の人間が属性から直接に従うことへ移す補完が要る。 人間の力が無限の自然の力の有限な表現だという第一段と、すべての変化を自分だけで説明することは不可能だという第二段は別である。保護する秩序が無限であるだけでは、保護される者も無限とはいえない。第一部命題21を使うには、神の絶対的な属性から当の人間が直接に従うという、より狭い前提が必要である。この局所例は、外から破壊されうるという公理の可能性と、保護込みの秩序で現に変化が起こることを区別するが、命題4全体の反例にはしない。',
r'''\begin{gathered}
\inferrule{\color{added}\text{保存する力の有限な表現}}
 {\text{第一部命題24の系・34}\quad\text{第三部命題7}}{\mathrm{NaturalPart}(h)}\\[.5em]
\inferrule{\text{第三部命題4・6と下記の二つの補完}}
 {\inferrule{\color{added}\text{自らの変化だけなら外の破壊を排除}}{[\mathrm{SoleChangesPossible}(h)]^1}{\forall c\,\neg\mathrm{Destroys}(c,h)}\quad\color{added}\text{破壊排除から永久保存}}{\mathrm{Permanent}(h)}\\[.5em]
\inferrule{\color{added}\text{保存原因の二分}}
 {\mathrm{Permanent}(h)}{\mathrm{FiniteSelf}(h)\lor\mathrm{InfiniteSource}(g,h)}\\[.5em]
 \inferrule{\text{命題3と}\color{added}\text{自己保存なら対抗できる}}
 {\mathrm{FiniteSelf}(h)\quad \exists c\,(h\prec c\land D_{\rm can}(c,h))}{\bot}\\[.5em]
\inferrule{\text{第一部命題21と有限性}}
 {\inferrule{\color{added}\text{全秩序から当人の直接帰結}}
 {\inferrule{\text{第一部命題16と}\color{added}\text{人間の観念に即した全秩序}}{\mathrm{InfiniteSource}(g,h)}{\mathrm{WholeOrderInView}(g,h)}}{\exists a\,(\mathrm{AttributeOf}(a,g)\land\mathrm{Direct}(a,h))}}{\bot}
\end{gathered}''','ThroughIIIAgency.IV04','Ethica/Closed/FinitePassivity.lean')

edit('IV','命題5','IV.5',
r'''\begin{aligned}
 &\mathrm{Human}(h)\land\mathrm{FiniteDeterminate}(h)\land G(g)\land
 \mathrm{InCase}(w,h,e)\land\mathrm{Suffers}(h,e)\\
 &\quad\to \neg\mathrm{OwnOnly}(w,h,e)\land
 \exists c\,\bigl[\mathrm{Contributes}(w,h,e,c)\land \mathrm{Cmp}_{F}(w,h,e,c)\\
 &\hspace{42mm}\land \mathrm{Cmp}_{G}(w,h,e,c)\land\mathrm{Cmp}_{P}(w,h,e,c)\bigr].
\end{aligned}''',
'第二部命題16で、同じ身体変状の観念が自分と外的な身体の双方の本性を含むことを得る。そこから強さ・増大・存続が同じ外因との力の比較によって定まることは補完である。ここでは三つに数値を割り当てず、それぞれを説明する関係を区別する。 外の原因を含めて受動を説明することと、両方の力の値を比較するだけで持続まで一意に決まることは別である。同じ二つの力でも働き方が違えば持続は変わりうる。第二部命題16は前者を支えるが、後者の数値的な読みまでは与えない。',
r'''\begin{gathered}
\inferrule{\text{第三部命題7と}\color{added}\text{自己の本質だけでは不足}}
 {\mathrm{Suffers}(h,e)\quad\text{自己保存と本質の同じ作用範囲}}{\neg\mathrm{OwnOnly}(w,h,e)}\\[.5em]
\inferrule{\text{本部命題2と}\color{added}\text{外的身体の寄与}}
 {\mathrm{Suffers}(h,e)\quad\mathrm{InCase}(w,h,e)}{\text{同じ受動への外因 }c}\\[.5em]
\inferrule{\text{第二部命題16と}\color{added}\text{同じ身体の相互作用}}
 {\text{同じ受動への外因 }c}{\text{一つの変状観念に両方の身体の本性}}\\[.5em]
\inferrule{\color{added}\text{両本性から三つの力の比較}}
 {\text{同じ外因と、両方の本性を含む変状観念}}{\mathrm{Cmp}_F(w,h,e,c)\land\mathrm{Cmp}_G(w,h,e,c)\land\mathrm{Cmp}_P(w,h,e,c)}
\end{gathered}''','ThroughIIIAgency.IV05 / IV05FromCause','Ethica/Closed/PassionStrength.lean')

edit('IV','命題6','IV.6',
r'''\begin{aligned}
 &\mathrm{Human}(h)\land\mathrm{FiniteDeterminate}(h)\land G(g)\land\mathrm{Sing}(h)\\
 &\quad\to \exists w,e\,\bigl[\mathrm{Case}(w)\land \mathrm{InCase}(w,h,e)\land\mathrm{Suffers}(h,e)\\
 &\hspace{29mm}\land\mathrm{Outweighs}(w,h,e)\land\mathrm{StubbornlyAdheres}(w,h,e)\bigr].
\end{aligned}''',
'命題3のより強い外因が、当の人間の受動に寄与しうることを明示する。命題5の証明で使った同じ外因を固定する経路を再利用し、外因の優越が受動の優越となることと、その受動がしつこくとどまることを別々に補完する。特定の時刻に現に起きるとも、無期限にとどまるとも言わない。身体変状が第二部命題16で表象できる範囲の証明である。 強い外因ほど強い受動を生む規則でも、実際の受動が当人の力を越えるとは限らない。命題3の外因の序列を命題6の受動の序列に移すには、当人の力を越える受動が実現する条件が要る。',
r'''\begin{gathered}
\inferrule{\text{命題3と}\color{added}\text{強い外因が同じ受動に寄与しうる}}
 {\mathrm{Sing}(h)\quad\exists c\,(h\prec c)}{\text{許容事例 }w\text{ で } e\text{ に }c\text{ が寄与}}\\[.5em]
\inferrule{\text{命題5の外因固定経路}}{\text{同じ }w,e,c}{\mathrm{Cmp}_F(w,h,e,c)\land\mathrm{Cmp}_P(w,h,e,c)}\\[.5em]
\inferrule{\color{added}\text{外因の優越を受動へ移す}}
 {h\prec c\quad\mathrm{Cmp}_F(w,h,e,c)}{\mathrm{Outweighs}(w,h,e)}\\[.5em]
\inferrule{\color{added}\text{優越から同じ受動の固着}}
 {\mathrm{Outweighs}(w,h,e)\quad\mathrm{Cmp}_P(w,h,e,c)}{\mathrm{StubbornlyAdheres}(w,h,e)}
\end{gathered}''','ThroughIIIAgency.IV06 / IV06WithCause','Ethica/Closed/PassionStrength.lean')

edit('IV','命題7','IV.7',
r'''\begin{gathered}
\Gamma_7(w,h,e,g):=\mathrm{Human}(h)\land\mathrm{FiniteDeterminate}(h)\land G(g)\\
\land\mathrm{InCase}(w,h,e)\land\mathrm{Suffers}(h,e)
 \land[\mathrm{Checked}(w,h,e)\lor\mathrm{Removed}(w,h,e)],\\
\Gamma_7(w,h,e,g)\to\exists b,x,y,o,i,z\,[B_7(w,h,e,b,x,y,o,i)\\
{}\land\mathrm{FromIdea}(w,h,i,z)\land\mathrm{Opp}_A(w,h,z,e)\land\mathrm{Str}_A(w,h,z,e)].
\end{gathered}''',
r'$B_7$ は次の系に展開する。この証明は、当の受動が抑制または除去された場合に、実際にどの身体変状と観念が対応するかを示す。より強いものがあるという公理だけで、そのものがここで働いたとは言えない。軽い抑制と破壊を区別し、後者にだけ第三部命題5を使う。第二部命題6の属性に関する因果の制約だけではこの身体的出来事は得られないので、出来事の特定は補完に置く。感情一般への拡張と逆向きの十分性は示さない。',
r'''\begin{gathered}
\inferrule{\color{added}\text{介入する同じ身体の出来事}}
 {\text{命題5での存続の比較}\quad\mathrm{Checked}\lor\mathrm{Removed}}
 {\text{より強い身体変状 }y\text{ と抑制または破壊}}\\[.55em]
\inferrule{\color{added}\text{抑制から当の身体での対立}}
 {\mathrm{BodyChecks}(w,y,x)}{\mathrm{Opp}_B(w,y,x)}
\quad
\inferrule{\text{第三部命題5と}\color{added}\text{破壊から当の身体での対立}}
 {\mathrm{Destroys}(y,x)}{\mathrm{Opp}_B(w,y,x)}\\[.55em]
\inferrule{\text{第二部命題13・12}}{\text{本人の身体 }b\text{ の同じ出来事 }o}
 {\mathrm{Rep}(i,b,o)\land\mathrm{Perceives}(h,i)}\\[.55em]
\inferrule{\color{added}\text{身体の比較を当の感情へ移す}}
 {\mathrm{Opp}_B(w,y,x)\quad\mathrm{Str}_B(w,y,x)\quad\mathrm{Rep}(i,b,o)}
 {\mathrm{FromIdea}(w,h,i,z)\land\mathrm{Opp}_A(w,h,z,e)\land\mathrm{Str}_A(w,h,z,e)}
\end{gathered}''','ThroughIIIAgency.IV07','Ethica/Closed/CounterPassion.lean')

edit('IV','命題7の系','IV.7c',
r'''\begin{gathered}
B_7(w,h,e,b,x,y,o,i):=\mathrm{DirectBody}(h,b)\land\mathrm{Original}(w,h,e,x)\\
{}\land\mathrm{Counter}(w,h,b,o,y)\land\mathrm{Rep}(i,b,o)\land\mathrm{Perceives}(h,i)\\
{}\land\mathrm{Opp}_B(w,y,x)\land\mathrm{Str}_B(w,y,x),\\
\Gamma_7(w,h,e,g)\to\exists b,x,y,o,i\,B_7(w,h,e,b,x,y,o,i).
\end{gathered}''',
'前命題から、同じ身体で前の変状に対立し、しかもより強い変状が生じ、その出来事の観念を本人が知覚するという部分を取り出す。',
r'''\inferrule{\text{命題7・存在と連言の除去}}
 {\Gamma_7(w,h,e,g)\quad \text{命題7の同じ }b,x,y,o,i,z}
 {\exists b,x,y,o,i\,B_7(w,h,e,b,x,y,o,i)}''',
'ThroughIIIAgency.IV07c','Ethica/Closed/CounterPassion.lean')

edit('IV','命題8','IV.8',
r'''\begin{gathered}
\Gamma_8:=\mathrm{Human}(h)\land\mathrm{FiniteDeterminate}(h)\land G(g)
\land\mathrm{DirectBody}(h,b)\\
{}\land\mathrm{Occurs}(b,o)\land\mathrm{Concerns}(h,e,b,o),\\
\Gamma_8\to\exists i,k\,\bigl[\mathrm{Rep}(i,b,o)\land\mathrm{Obj}(k)=\mathrm{exists}(\mu(i))\\
{}\land(\mathrm{Good}(h,e)\leftrightarrow\mathrm{Joy}(h,b,o,i)\land\mathrm{Aware}(h,i,k)\land W_+(h,e,o))\\
{}\land(\mathrm{Bad}(h,e)\leftrightarrow\mathrm{Sad}(h,b,o,i)\land\mathrm{Aware}(h,i,k)\land W_-(h,e,o))\bigr].
\end{gathered}''',
r'精神が知るのは、同じ身体変状の観念 $i$ と、その観念そのものを対象とする観念 $k$ である。第二部命題22は、この範囲で反省と知覚を与える。二つの観念を数的に同一とはしない。喜びと悲しみの式には、観念だけでなく、その観念が表す身体と作用を残す。同じ観念が二つの作用を表す場合でも、片方だけが活動力を弱めることを表せる。第四部定義1・2の「確かに知る」を残すため、当のものに効用または阻害を確かに帰せることを $W_+,W_-$ とした。喜んだだけで正しく善と判断したことにはならない。 当の感情を自覚することと、対象が実際に自分の存続に役立つと知ることは別である。現に増した行為力を当の作用で有用と読むなら、単なる誤った有用性判断は反例にならない。命題8については、力の変化、自覚、対象についての知を同一視できる範囲を残した。',
r'''\begin{gathered}
\inferrule{\text{第二部命題13・22（命題21を使用）}}
 {\text{本人の身体 }b\text{ における同じ出来事 }o}
 {\mathrm{Rep}(i,b,o)\land\mathrm{Obj}(k)=\mathrm{exists}(\mu(i))\land\mathrm{Perceives}(h,k)}\\[.5em]
\inferrule{\color{added}\text{同じ変状の反省として自覚}}
 {\text{同じ変状の観念 }i\text{ を知り、その反省 }k\text{ を知る}}{\mathrm{Aware}(h,i,k)}\\[.5em]
\inferrule{\text{第三部命題7と}\color{added}\text{保存と力の増減の対応}}
 {\mathrm{Concerns}(h,e,b,o)}{\text{効用・阻害と、その同じ変状での力の増減}}\\[.5em]
\inferrule{\color{added}\text{同じ変状の喜びと悲しみ}}
 {\text{同じ変状での力の増減}\quad\mathrm{Rep}(i,b,o)}{\mathrm{Joy}(h,b,o,i)\text{ または }\mathrm{Sad}(h,b,o,i)\text{ との対応}}\\[.5em]
\inferrule{\text{第四部定義1・2と}\color{added}\text{確かな帰属を保持}}
 {\text{同じ感情の自覚と当のものへの確かな帰属}}{\text{善・悪の認識との二つの同値}}
\end{gathered}''','ThroughIIIAgency.IV08','Ethica/Closed/ConsciousEvaluation.lean')

edit('IV','命題9','IV.9',
r'''\begin{gathered}
\Gamma_9\land\mathrm{Now}(h,e,t,a)\land\mathrm{Excl}(h,e,t,c)\\
 \to\exists i\,\bigl[\mathrm{Rep}(i,b,o)\land \mathrm{Here}(h,e,i,t)\land
  (\mathrm{Compare}(h,e,i,t,a,c)\to\\[-.2em]\hspace{15mm}\mathrm{StrImg}(h,i,t,a,c)\land\mathrm{StrAff}(h,i,t,a,c))\bigr].
\end{gathered}''',
r'$\Gamma_9$ は本人の直接の身体に生じる外的身体の変状を、現在の現前を妨げるものなしに知覚するための前提をまとめたもの。比較では、同じ対象・観念・その観念を持つ時刻を固定し、双方でそれに注意し、他の条件を揃える。第二部命題17から現前像は得られるが、他の像が現前を排除すると、どれほど元の像や感情が弱まるかは出ない。強度の向きだけを補完し、数値は置かない。 比較の添字は同じ精神・同じ像・同じ身体作用に対する見方であり、別々の世界を量化するものではない。像の強さが違っても感情は同じ強さのままになる例を分けた。 不在を明示的に想像する場合と、現前を肯定しないだけの場合は別である。さらに、不在を想像する場合に限定しても、第二部命題17が直接に与えるのは現前の表象についての条件であって、感情が必ず厳密に弱まることではない。',
r'''\begin{gathered}
\inferrule{\text{第二部命題17}}{\Gamma_9}{\mathrm{Rep}(i,b,o)\land\mathrm{Here}(h,e,i,t)}\\[.5em]
\inferrule{\color{added}\text{現前と排除の比較}}
 {\mathrm{Now}(h,e,t,a)\land\mathrm{Excl}(h,e,t,c)}{\mathrm{LessExcl}(h,e,t,a,c)}\\[.5em]
\inferrule{\color{added}\text{排除差から像の強さ}}
 {\mathrm{Here}(h,e,i,t)\quad\mathrm{Compare}(h,e,i,t,a,c)\quad\mathrm{LessExcl}(h,e,t,a,c)}{\mathrm{StrImg}(h,i,t,a,c)}\\[.5em]
\inferrule{\color{added}\text{同じ像から感情の強さ}}
 {\mathrm{Rep}(i,b,o)\quad\mathrm{StrImg}(h,i,t,a,c)\quad\text{双方で同じ観念に注意}}{\mathrm{StrAff}(h,i,t,a,c)}
\end{gathered}''','ThroughIIIEmbodied.IV09 / IV09Compare','Ethica/Closed/ComparativePresence.lean')

edit('IV','命題9の系','IV.9c',
r'''\begin{gathered}
\Gamma_9\land(r=\mathrm{past}\lor r=\mathrm{future})\land\mathrm{Side}(h,e,t,a,\mathrm{present})
 \land\mathrm{Side}(h,e,t,c,r)\\
 \to \exists i\,\bigl[\mathrm{Rep}(i,b,o)\land
 (\mathrm{IsolatedDates}(h,i,t,\mathrm{present},r)\land\mathrm{Compare}(h,e,i,t,a,c)\\
 {}\to \mathrm{Aspect}(i,\mathrm{present})=\mathrm{Aspect}(i,r)
 \land\mathrm{StrImg}(h,i,t,a,c)\land\mathrm{StrAff}(h,i,t,a,c))\bigr].
\end{gathered}''',
'第三部命題18が同じとするのは、時づけを別にしたときの、孤立した像の身体的な中身である。現在を排除する像を加えた比較での強さまで同じだとは言わない。現在の想像と過去・未来の想像の条件から、当の場面で実際に現在が排除されることへ移る一歩は補完である。 別経路では、第二部命題17から表象の観念を取り出し、人・身体・対象・作用・実際の時点・観念を揃えたまま第三部命題18の限定形を使う。作用が同じだという結果から現在の排除は出ない。時づけから排除へ、排除から像の強さへ、像から感情の強さへ移す三箇所を分けて明記した。',
r'''\begin{gathered}
\inferrule{\text{第三部命題18}}{\text{同じ像を現在と過去・未来に時づける}}
 {\mathrm{Aspect}(i,\mathrm{present})=\mathrm{Aspect}(i,r)}\\[.5em]
\inferrule{\color{added}\text{時づけの違いによる現在の排除}}
 {\text{現在と過去・未来、同じ像の中身}}{\mathrm{Now}(h,e,t,a)\land\mathrm{Excl}(h,e,t,c)}\\[.5em]
\inferrule{\text{命題9と同じ比較経路}}
 {\mathrm{Now}(h,e,t,a)\land\mathrm{Excl}(h,e,t,c)\quad\mathrm{Compare}(h,e,i,t,a,c)}
 {\mathrm{StrImg}(h,i,t,a,c)\land\mathrm{StrAff}(h,i,t,a,c)}
\end{gathered}''','ThroughIIIEmbodied.IV09c','Ethica/Closed/ComparativePresence.lean')

edit('IV','命題10','IV.10',
r'''\begin{gathered}
\mathrm{Rep}(i,b,o)\land\mathrm{Here}(h,e,i,t)\land\mathrm{Compare}(h,e,i,t,a,c)\\
{}\land(r=\mathrm{past}\lor r=\mathrm{future})\land
\mathrm{Side}(h,e,t,a,r)\land\mathrm{Side}(h,e,t,c,r)\land\mathrm{Nearer}(h,e,t,a,c)\\
{}\to \mathrm{StrImg}(h,i,t,a,c)\land\mathrm{StrAff}(h,i,t,a,c).
\end{gathered}''',
'二つの未来、または二つの過去を比較する。実際の時間差でなく、想像で近い方の現在の排除が弱いことを原文は自明としており、この一歩を補完にした。命題9の現在と非現在の二値の対比をそのまま使わず、同じ比較経路を用いる。 近い出来事では現前が排除される度合いが小さいと認めても、現前と排除を二つに分ける命題9だけでは、二つの排除された像の間で感情の強さを順序づけられない。段階的な排除を段階的な強さに移す比較原理が要る。 別経路では、命題9の系と同じ出来事に比較を固定する。命題9の系で必要な現在と非現在の対比は使わず、近さから排除の弱さへ進む条件だけを置く。その先の二段は同じ比較定理を直接使う。',
r'''\inferrule{\text{命題9と同じ比較経路}}
 {\inferrule{\color{added}\text{近い想像は排除が弱い}}
 {\text{同じ過去または未来}\quad\mathrm{Nearer}(h,e,t,a,c)}{\mathrm{LessExcl}(h,e,t,a,c)}\quad\mathrm{Compare}(h,e,i,t,a,c)}
 {\mathrm{StrImg}(h,i,t,a,c)\land\mathrm{StrAff}(h,i,t,a,c)}''',
'ThroughIIIEmbodied.IV10','Ethica/Closed/ComparativePresence.lean')

edit('IV','命題11','IV.11',
r'''\begin{gathered}
\mathrm{Shared}(h,b,e,o,i,t)\land\mathrm{Pair}(a,c)\land
\mathrm{AsNecessary}(h,e,t,a)\land\mathrm{AsNonnecessary}(h,e,t,c)\\
{}\to \mathrm{StrAff}(h,i,t,a,c).
\end{gathered}''',
'比較するのは同じ物事についての二つの想像であり、物事そのものの必然性ではない。必然的だと想像することから現在の現前を肯定することへ、非必然的だと想像することから現在の現前を排除することへ進む二つの段を分けた。後者は「必然的ではない」の論理的な意味からは出ず、第一部命題33備考1もその移行を与えない。 必然的ではないと想像することは、そのものが今存在しないと想像することではない。今存在しているが必然とは考えない場合も命題33備考1の意味から排除されず、命題9を適用するには別途、現前の排除が必要である。別経路では、同じ身体作用に属する二つの見方だけを比べ、必然・非必然の分類を現前・排除につなぐ箇所を各一条件にした。現実の存在はどちらからも結論しない。',
r'''\begin{gathered}
\inferrule{\color{added}\text{必然と想像すると現前を肯定}}
 {\mathrm{AsNecessary}(h,e,t,a)}{\mathrm{Now}(h,e,t,a)}\\[.5em]
\inferrule{\color{added}\text{非必然の想像から現前の排除}}
 {\mathrm{AsNonnecessary}(h,e,t,c)}{\mathrm{Excl}(h,e,t,c)}\\[.5em]
\inferrule{\text{命題9と同じ比較経路}}{\mathrm{Now}(h,e,t,a)\land\mathrm{Excl}(h,e,t,c)\quad\mathrm{Pair}(a,c)}
 {\mathrm{StrAff}(h,i,t,a,c)}
\end{gathered}''','ThroughIIIEmbodied.IV11','Ethica/Closed/ModalComparativePresence.lean')

edit('IV','命題12','IV.12',
r'''\begin{gathered}
\mathrm{Shared}(h,b,e,o,i,t)\land\mathrm{Pair}(a,c)
 \land\mathrm{PossibleByCauses}(e)\land\mathrm{ContingentByEssence}(e)\\
{}\land\mathrm{AsPossibleFuture}(h,e,t,a)\land\mathrm{AsContingent}(h,e,t,c)\\
{}\land\mathrm{KnowsNotNow}(h,e,t,a)\land\mathrm{KnowsNotNow}(h,e,t,c)
\to\mathrm{StrAff}(h,i,t,a,c).
\end{gathered}''',
'現在には存在しないと知る点を双方で揃える。そのことと、将来に存在すると考える手がかりがあることは両立する。定義3・4の本質・原因についての未決定性から、存在を支持する像の有無が直接には出ないので補完を置いた。支持する像がある方で「現在の排除が弱い」という比較も別の補完であり、現在の不在についての知を否定するものではない。 結果を生むか分からない原因に目を向けても、それだけでは将来の実現を支持する像を得ない。第三部命題18を使うには未来の対象の像が実際にどう働くかが別に必要であり、「原因を考える」から希望・恐れを強める表象には直接進めない。別経路で感情に差をつけるのは、同じ対象の不在を双方が知ったうえで片方にだけ存在を支持する像があり、その違いが当の像の排除を弱める場合である。',
r'''\begin{gathered}
\inferrule{\color{added}\text{原因未決定でも将来を支持する像}}
 {\mathrm{PossibleByCauses}(e)\land\mathrm{AsPossibleFuture}(h,e,t,a)}{\mathrm{Supports}(h,e,t,a)}\\[.5em]
\inferrule{\color{added}\text{本質未決定で支持像がない場合}}
 {\mathrm{ContingentByEssence}(e)\land\mathrm{AsContingent}(h,e,t,c)}{\neg\mathrm{Supports}(h,e,t,c)}\\[.5em]
\inferrule{\color{added}\text{現在の不在を揃えた支持の比較}}
 {\mathrm{Supports}(h,e,t,a)\quad\neg\mathrm{Supports}(h,e,t,c)\quad\text{双方で現在の不在を知る}}
 {\mathrm{LessExcl}(h,e,t,a,c)}\\[.5em]
\inferrule{\text{命題9と同じ比較経路}}
 {\mathrm{LessExcl}(h,e,t,a,c)\quad\mathrm{Pair}(a,c)}{\mathrm{StrAff}(h,i,t,a,c)}
\end{gathered}''','ThroughIIIEmbodied.IV12','Ethica/Closed/ModalComparativePresence.lean')

edit('IV','命題12の系','IV.12c',
r'''\begin{gathered}
\Gamma_{12c}(h,b,e,o,i,t,a,n,f,c)\to\mathrm{StrAff}(h,i,t,a,c),\\
(a,n,f,c)=(\text{現在},\text{近い未来},\text{遠い可能な未来},\text{偶然の想像}).
\end{gathered}''',
'同じ観念について、現在・近い未来・遠い可能な未来・偶然という四つの事例を揃え、三つの比較をつなぐ。四つは、同じ身体作用を表す一つの観念についての見方であって、別々の出来事ではない。共通モデルでは、現在の不在と、本質だけから存在を決められないことを別の条件にした。原文の「はるかに弱い」は、ここでは厳密な比較の向きまでであり、差の大きさを定めてはいない。別経路の証明項は、同じ人・身体・対象・作用・実際の時点・観念のまま命題9の系、命題10、命題12を順に呼び出す。合成に要る推移性は、その二段にだけ置く。 さらに第二部命題18で、手がかり120から対象108を呼び戻す。第二部命題44の系1の備考にならい、呼び戻された対象に未来という位置づけを与えた場合だけ、その像が将来を支える事例とした。実際の想像時点に対象108は存在しない。将来の出現を確定したわけでも、不在の認識だけから強さの序列を得たわけでもない。',
r'''\inferrule{\color{added}\text{感情の強さの比較を合成}}
 {\text{命題9の系と同じ経路：}a\succ n \quad
  \text{命題10：}n\succ f \quad \text{命題12：}f\succ c}
 {\mathrm{StrAff}(h,i,t,a,c)}''','ThroughIIIEmbodied.IV12c','Ethica/Closed/ModalComparativePresence.lean')

edit('IV','命題13','IV.13',
r'''\begin{gathered}
\Gamma_{13}(h,g,b,d,e,t,a,c)\to
\exists o,i\,[\mathrm{Rep}(i,b,o)\land\mathrm{Recall}(h,e,t)\\
{}\land\mathrm{Here}(h,e,i,t)\land
(\mathrm{Pair}_{h,e,i,t}(a,c)\to\mathrm{StrAff}(h,i,t,a,c))].
\end{gathered}''',
r'$\Gamma_{13}$ では、過去として思い出す場合 $a$ と偶然として想像する場合 $c$ の両方で、同じ対象 $e$ が現在には存在しないと知っている。前者には、本人の身体に残った別の像 $d$ がその物事を思い出させるという前提を置く。第二部命題18・17をこの同じ対象に適用する。「いまあるかのように」想像することと、いま存在すると判断することは異なる。回想が存在を支持する像として働く段と、その像がある方で排除が弱いと比較する段は補完である。 過去のものを思い出す像があっても、現在の不在を示す別の像の効力まで失われるとは限らない。現前するかのように眺めるという回想の経路から、両方の像が働いた結果の感情が偶然の像より強いとするには、回想による支えが当の比較に及ぶ条件が要る。共通モデルでは、対象120の痕跡から別の対象108を回想する。後者は現在に不在のままであり、その同じ観念を過去として見る場合と偶然として見る場合を比較した。 別経路では、命題12の系で未来と偶然を比べたときと同じ対象108・身体作用・観念を使い、過去の想起による支えだけを入れ替えた。未来の位置づけと過去の想起を同一にせず、現在の不在を知っているという条件と、像の強さを感情に移す規則だけを共有する。',
r'''\begin{gathered}
\inferrule{\text{第二部命題18・17}}
 {\text{本人の身体で別の像が同じ対象 }e\text{ を呼び戻す}}
 {\mathrm{Recall}(h,e,t)\land\mathrm{Here}(h,e,i,t)}\\[.5em]
\inferrule{\color{added}\text{過去の回想が存在を支持}}
 {\mathrm{Recall}(h,e,t)\quad\mathrm{Here}(h,e,i,t)\quad\text{過去として思い出す }a}
 {\mathrm{Supports}(h,e,t,a)}\\[.5em]
\inferrule{\text{命題12と同じ支えの比較}}
 {\mathrm{Supports}(h,e,t,a)\quad\neg\mathrm{Supports}(h,e,t,c)\quad\text{双方で現在の不在を知る}}
 {\mathrm{LessExcl}(h,e,t,a,c)}\\[.5em]
\inferrule{\text{命題9と同じ比較経路}}
 {\mathrm{LessExcl}(h,e,t,a,c)\quad\mathrm{Pair}_{h,e,i,t}(a,c)}
 {\mathrm{StrAff}(h,i,t,a,c)}
\end{gathered}''','ThroughIIIEmbodied.IV13','Ethica/Closed/RememberedComparison.lean')

edit('IV','命題14','IV.14',
r'''\begin{gathered}
\Gamma_{14}^{T}(w,h,e,i,q,k)\to\neg\mathrm{ChecksQuaTruth}(w,h,e,k),\\
\Gamma_{14}^{A}(w,h,e,v,k)\to\exists b,y,o,i,z\,[\mathrm{CounterState}(w,h,b,o,y)\\
{}\land\mathrm{Rep}(i,b,o)\land\mathrm{True}(k)\land\mathrm{Aware}(h,i,k)
\land(\mathrm{Joy}(h,b,o,i)\lor\mathrm{Sad}(h,b,o,i))\\
{}\land\mathrm{CarriesEval}(w,h,v,i,k,z)\land\mathrm{Opp}_A(w,h,z,e)\land\mathrm{Str}_A(w,h,z,e)].
\end{gathered}''',
r'第一の経路は、抑制される感情の積極的内容 $q$ を取り出し、真の認識 $k$ が真であるというだけで抑制できるなら、その内容が除去されるという補完を置いて命題1と同じ反証を使う。第二の経路は、評価を通じて抑制が実際に起きた場合である。命題7の対抗感情が働く同じ身体的出来事を、命題8で自覚される評価と照合する。式の中の $b,y,o$ は、対抗する変状が起きる身体、その変状、作用を表す。この三つを残すことで、命題8の評価を別の作用の評価にすり替えない。より強く対立するという条件だけで、抑制が起きるとは証明しない。 同じ評価が実際に抑えるなら、命題7で、対立し強い感情として働くことが必要になる。真であるかぎりで抑制できないという別経路には、その抑制が受動の積極的内容を除くという同定が要る。対立し強ければ必ず抑えるという逆は用いない。共通モデルでは、同じ観念とその反省が、作用の違いによって別の評価対象・別の感情の向きに関わる。真であることと評価を固定しても、受動の力が下がるのは実効的な連結を置いた場合に限る。',
r'''\begin{gathered}
\inferrule{\text{命題1の積極的内容についての反証}}
 {\inferrule{\color{added}\text{真だけによる抑制なら積極的内容を除去}}
 {[\mathrm{ChecksQuaTruth}(w,h,e,k)]}{\mathrm{ErasedByTruthAsSuch}(h,i,q)}}{\bot}\\[.55em]
\inferrule{\text{命題7と}\color{added}\text{評価は同じ受動への介入}}
 {\mathrm{ChecksThroughEval}(w,h,e,k)}{\text{同じ身体に強い対抗感情 }z}\\[.55em]
\inferrule{\text{命題8}}
 {\text{比較される同じ評価・その反省的な観念 }k}{\mathrm{Aware}(h,i,k)\land(\mathrm{Joy}(h,b,o,i)\lor\mathrm{Sad}(h,b,o,i))}\\[.55em]
\inferrule{\color{added}\text{対抗感情と同じ評価の照合}}
 {\text{同じ出来事の評価と対抗感情 }z}{\mathrm{CarriesEval}(w,h,v,i,k,z)}
\end{gathered}''',
'ThroughIIIAgency.IV14TruthAspect / IV14AffectAspect','Ethica/Closed/EvaluativeRestraint.lean')

edit('IV','命題15','IV.15',
r'''\begin{gathered}
\Gamma_{15}(h,g,b,e,o)\to\exists i,k,d\,[\mathrm{FromEval}(h,e,b,o,i,k,d)\land\mathrm{Acts}(h,d)\\
{}\land\mathrm{OwnPowerOnly}(h,d)\land \exists w,p,q\,
 [\mathrm{Case}(w)\land\mathrm{FromPassion}(w,h,p,q)\\
{}\land\mathrm{Opposes}(w,h,q,d)\land\mathrm{Stronger}(w,h,q,d)\\
{}\land(\mathrm{Restrains}(w,h,d,q)\lor\mathrm{Extinguishes}(w,h,d,q))]].
\end{gathered}''',
'命題8で得るのは、身体 $b$ の作用 $o$ に即した評価である。欲望の由来を示す式にも $b,o$ を残し、別の作用の評価から生じた欲望を代入しない。評価から欲望を取り出す補完にも、評価対象が当の作用に関わり、観念がその作用を表すという二条件を明記した。 別経路では、欲望が向く対象とそれを実現する行為を区別し、害と認めた対象108を避ける向きと、その向きの自覚を明示した。この二条件を置く場合に限って、評価に由来する同じ能動106に、108を避ける欲望を結びつけられる。両条件を置かなくても、その評価と能動は成り立つ。別の対象120を求める従来の欲望や、競合による抑制を、この回避からは導かない。 第三部命題28で対象108を除くこと自体を目指せる場合にも、その目的が能動106を導くことと、本人がその行為の目的として自覚することは別に要る。前者だけ、あるいは両方とも欠く場合を、同じ評価・行為のまま区別した。 同じ事例の競合を検査すると、回避の欲望より大きい強さを割り当てても、受動から当の競合が生じること、同じ対象に反対の向きでかかわること、その競合がこの行為に働くことのどれかを欠けば、抑制を得ない。強さの数値はこの例の設定であり、原文の尺度ではない。欲望のその同じ原因が真で十全であり、本人がそれを知覚するという条件のもと、第三部命題1によりその欲望は能動である。他方、命題6からは、本人の力を上回りうる受動と、その受動に実際に寄与する外因を同じ事例で得る。その受動から、より強く、しかも対立する欲望が生じることを補完する。対立と優越が実際の抑制に至る段も独立の補完であり、命題7の逆は用いない。ここでは一つの許容事例の存在までを示し、「多くの欲望」の数や頻度は示さない。 強い欲望が存在しても、真の認識から生じるその欲望と競合するとは限らない。対立しない別の欲望だけが強く、対立する欲望が同じ強さにとどまる場合、命題7の抑制条件は満たされない。第三部命題37も、競合する対象を指定する定理ではない。共通モデルでは、善を知る同じ出来事の反省的な観念が真で十全であり、そこから能動な作用が出るところまで確認した。しかし、その作用は第三部で定めた自覚された欲求を満たさない。したがって、能動であることだけをもって当の評価から生じた欲望と置き換えることはできない。',
r'''\begin{gathered}
\inferrule{\text{命題8と}\color{added}\text{意識した評価から同じ欲望}}
 {\text{同じ身体変状を評価し、十全なその観念を知る}}{\mathrm{FromEval}(h,e,b,o,i,k,d)\land\mathrm{FromIdea}(h,k,d)}\\[.6em]
\inferrule{\text{第三部命題1・7と}\color{added}\text{能動の欲望は本人の力だけで説明}}
 {\mathrm{FromIdea}(h,k,d)\quad\mathrm{Adequate}(k)}{\mathrm{Acts}(h,d)\land\mathrm{OwnPowerOnly}(h,d)}\\[.6em]
\inferrule{\text{命題6の外因を保つ経路と}\color{added}\text{より強く対立する欲望への移行}}
 {\text{優越しうる受動と、同じ受動の力を定める外因}}
 {\mathrm{FromPassion}(w,h,p,q)\land\mathrm{Opposes}(w,h,q,d)\land\mathrm{Stronger}(w,h,q,d)}\\[.6em]
\inferrule{\color{added}\text{その事例での抑制または消滅}}
 {\mathrm{FromPassion}(w,h,p,q)\quad\mathrm{Opposes}(w,h,q,d)\quad\mathrm{Stronger}(w,h,q,d)}
 {\mathrm{Restrains}(w,h,d,q)\lor\mathrm{Extinguishes}(w,h,d,q)}
\end{gathered}''',
'ThroughIIIAgency.IV15','Ethica/Closed/CompetingDesire.lean')

edit('IV','命題16','IV.16',
r'''\begin{gathered}\Gamma_{16}(h,g,b,e,o,t,a,c,d_1)\\[-.2em]
  \to\exists w,d_0,q\,[
   \mathrm{Case}(w)\land\mathrm{PleasingNow}(w,h,q)
   \land\mathrm{EasierWith}(w,h,q,d_1,d_0)].\end{gathered}''',
'現在の評価からの欲望を基準にし、同じ対象を未来として思い描く場合を比べる。命題9の系で感情の強さを比べ、命題15で基準の欲望を抑えうる競合を得る。そこから欲望そのものの強さを比較し、同じ競合が弱い方をより容易に抑えるとする二段は補完である。基準を抑えた競合が、現在快いものへの欲望に当たることも、当の比較に限って補う。 感情の強さをそれぞれの欲望の強さへ移すには、比較する欲望を同じ感情の由来に結びつける必要がある。さらに未来の欲望が弱いと認めても、現に抑えられる相手の範囲が必ず広がるわけではない。必要な競合の強度が下がるという閾値の読みとは区別する。 比較の添字 $a,c$ は同じ像の見方で、現在の競合 $q$ が働く事例 $w$ とは異なる。像と作用を先に固定して比較する別経路も検証した。対象120を使う例では、命題9の像と命題8の評価の対象が異なり、同じ身体作用だけではつながらない。対象108に切り替えた例では、命題8の害の評価と像の比較が、同じ対象・身体作用・観念にそろう。それでも評価を捉える真で十全な観念が生むのは能動であり、当の観念が生む欲望はこのモデルにない。したがって競合を比べるには、命題15が必要とする評価から欲望への接続を別に示す必要がある。接続の出力を現に成立する第三部命題9の欲望として読むなら、この例では同じ出力を能動106で代用することもできない。 別の条件付き検査では、能動106を回避の欲望に結びつけ、同じ競合が働くところまでを明示した。現在と未来の感情の比較を、同じ順序の欲望の強さに写すと、未来の方を抑えるのに必要な競合の強さは低い。この比較は、現在と未来の二つの欲望を現に見つけたという意味ではない。',
r'''\begin{gathered}
\inferrule{\text{命題9の系と}\color{added}\text{感情差を欲望の比較へ移す}}
 {\text{同じ評価についての現在と未来の比較}}{\mathrm{StrongerComparedDesire}(h,t,a,c,d_0,d_1)}\\[.5em]
\inferrule{\text{命題15と}\color{added}\text{同じ競合を現在の快に位置づける}}
 {\text{現在に向く評価からの基準の欲望 }d_0}{\text{それを抑えうる現在快いものへの欲望 }q}\\[.5em]
\inferrule{\color{added}\text{同じ競合による抑えやすさ}}
 {\mathrm{StrongerComparedDesire}(h,t,a,c,d_0,d_1)\quad\text{同じ競合 }q}
 {\mathrm{EasierWith}(w,h,q,d_1,d_0)}
\end{gathered}''','ThroughIIIEmbodied.IV16','Ethica/Closed/ComparativeDesire.lean')

edit('IV','命題17','IV.17',
r'''\begin{gathered}\Gamma_{17}(h,g,b,e,o,t,a,n,f,c,i,d_1)\\[-.2em]
  \to\exists w,d_0,q\,[
   \mathrm{Case}(w)\land\mathrm{PleasingNow}(w,h,q)
   \land\mathrm{EasierWith}(w,h,q,d_1,d_0)].\end{gathered}''',
'命題12の系の、現在として想像する場合と、現在はないと知り偶然として想像する場合の比較を使う。命題16と同じ条件で、その感情の比較を、それぞれから生じる欲望と、同じ競合による抑えやすさへ移す。「はるかに」の数値や確率、未来に向く欲望との差の大きさは定めない。本証明の比較基準は現在に向く欲望である。 偶然についての感情がさらに弱くても、それに対応する欲望の比較が要る。比較を認めても、実際にありうる競合が同じ二種類しかなければ、抑えられる相手の範囲は増えない。「いっそう容易」を競合に必要な力の低下と読む可能性は残る。 $a,n,f,c$ は像への見方であり、競合が生じる事例 $w$ と同じ型に置く必要はない。 同じ対象108について、現在としての像が偶然としての像より強く、対象108を害と認める場合を同時に検査した。この比較から評価に由来する欲望は得られない。このモデルで欲望の対象として登録されているのは120だけである。欲望の対象と欲望を実現する作用は別なので、二つの見方から二つの現実の欲望を数えることもできない。 同じ比較条件を置いた別経路では、現在・近い未来・偶然の見方を、同一の欲望についての三つの強さに対応させた。例では強さ9の競合が後二者を抑え、現在として捉える場合は抑えない。強さ12なら三者とも抑える。この差は必要な強さの差であって、実際の競合の数や抑えられる確率の差ではない。',
r'''\begin{gathered}
\inferrule{\text{命題12の系}}{\text{同じ観念を伴う、現在・近い未来・遠い可能な未来・偶然の比較}}
 {\mathrm{StrAff}(h,i,t,a,c)}\\[.5em]
\inferrule{\text{命題16と同じ経路：命題15と}\color{added}\text{同じ競合による抑えやすさ}}
 {\mathrm{StrAff}(h,i,t,a,c)\quad\text{評価からの欲望の同じ比較}}
 {\mathrm{EasierWith}(w,h,q,d_1,d_0)}
\end{gathered}''','ThroughIIIEmbodied.IV17','Ethica/Closed/ComparativeDesire.lean')

edit('IV','命題18','IV.18',
r'''\begin{gathered}
\Gamma_{18}(h,u,v,z,x,y,c,t)\to
\mathrm{OfPersistence}(h,z)\land\mathrm{JointSupport}(h,t,u,c,z)\\
{}\land\mathrm{CheckedBySadness}(h,t,v,y)\land v\prec_{h,t}u .
\end{gathered}''',
'喜びからの欲望と悲しみからの欲望を、同じ本人・時刻と、同じ自己保存の基礎で比べる。第三部命題7から、その基礎が本質の作用であると同時に自己保存の努力の作用でもあることを得る。喜びからの欲望は外因に助けられて基準を厳密に上回り、悲しみからの欲望は妨げられて基準を超えないという二段は補完である。これは悲しみやそれに由来する欲望に外因がないという意味ではない。加算や差の大きさは示さない。 喜びからの欲望が同じ基準値より強く、悲しみからの欲望がそれ以下なら、望んだ比較は推移律で従う。喜びが活動力を増すという定義だけで、当の欲望の強度まで同じ尺度で増すことや、悲しみの外因がその欲望の比較に現れないことまでは決まらない。 第三部命題15・19・20の例で同時に得た喜びと悲しみを、そのまま代入することはできない。回想された喜びには、現モデルの感情層で作用因が登録されておらず、呼び戻した手がかりをその作用因に置き換えられない。 この共通例では、作用因が登録された感情50は中立で、感情52は悲しみなので、作用因のある喜びは存在しない。別の条件付きモデルでは感情50を喜びとし、二つの欲望の由来と同じ自己保存の基準を明示する。その場合に命題18の比較をLeanで導いた。この別設定は第三部命題15で感情50が中立である場合と同じではない。',
r'''\begin{gathered}
\inferrule{\text{第三部命題7と}\color{added}\text{同じ欲望の基礎は本質の作用}}
 {\text{同じ人の二つの欲望が共通の基礎 }z\text{ を持つ}}{\mathrm{OfPersistence}(h,z)}\\[.5em]
\inferrule{\color{added}\text{喜びの外因による助け}}
 {\text{喜び }x\text{ に由来する欲望 }u\text{・同じ基礎 }z\text{・外因 }c}{z\prec_{h,t}u}\\[.5em]
\inferrule{\color{added}\text{悲しみによる妨げ}}
 {\text{悲しみ }y\text{ に由来する欲望 }v\text{・同じ基礎 }z}{v\preceq_{h,t}z}\\[.5em]
\inferrule{\color{added}\text{弱い比較と厳密比較の合成}}
 {v\preceq_{h,t}z\quad z\prec_{h,t}u}{v\prec_{h,t}u}
\end{gathered}''','ThroughIIIEmbodied.IV18','Ethica/Closed/DesireByValence.lean')

edit('IV','命題19','IV.19',
r'''\begin{gathered}
\Gamma_{19}(h,g,b,e,o,t)\to
 [\mathrm{JudgedGood}(h,e,t)\to\mathrm{SeeksFromNature}(h,e,t)]\\
 {}\land[\mathrm{JudgedBad}(h,e,t)\to\mathrm{AvoidsFromNature}(h,e,t)].
\end{gathered}''',
'正しい評価を扱う命題8とは区別し、善悪と判断したものが本人に喜び・悲しみの原因として現れることを、ここでの比較範囲について補う。善の側は喜びを対象に帰属させ、第三部命題28の促進を使う。悪の側は悲しみを帰属させるだけでなく、対象を取り除く結果を同じ対象の除去として想像する条件が要る。本性による追求・回避を本人の欲求の作用として扱うのであって、成功や因果的な独立を結論しない。 欲求がその人の本性の法則に沿うことと、その法則だけで当の対象を向く欲求を導けることは別である。同じ法則をもつ人が、外からのきっかけがある場合にだけこの対象を欲するなら、欲求の定義だけで証明末尾の「ただ自分の本性の法則から」は得られない。 第三部命題9・39の備考は、善と判断したから欲するという因果の向きを採らない。共通モデルでは対象120への欲望と喜びの帰属を主観的な好意的判断と読むと、その同じ対象への促進の努力がある。これを正しい善の判定や、判断そのものが欲望を起こしたという主張に移さない。除去の別経路では、害と認めた対象108と、その除去を思い描く場面で喜びが結びつく別の像120を分ける。両方の身体作用と喜びの帰属はもとの例にあるが、手がかりが表す結果を現に目指せることと、その結果が108を取り除く意味を持つことは別の条件である。いずれか一方を外しても、108の評価や像は残る。両条件を置く場合の結論は除去を目指すことまでで、除去が実際に起きたことは含まれない。 第四部命題15の能動106を生む観念と、除去の場面の喜びを結びつける像120は、同じ原因として扱わない。目標が定まっただけでは、当の能動がその目標を実現する行為として自覚されたとはいえない。',
r'''\begin{gathered}
\inferrule{\text{第三部命題28（促進）}}
 {\inferrule{\color{added}\text{善いとの判断と喜びの帰属}}
 {\mathrm{JudgedGood}(h,e,t)}{\text{同じ対象 }e\text{ に喜びを帰属}}}{\mathrm{AimProduce}(h,e,t)}\\[.5em]
\inferrule{\text{第三部命題28（除去）}}
 {\inferrule{\color{added}\text{悪いとの判断と悲しみの帰属}}
 {\mathrm{JudgedBad}(h,e,t)}{\text{同じ対象 }e\text{ に悲しみを帰属}}\quad\text{当の対象を除く結果の像}}
 {\mathrm{AimRemove}(h,e,t)}\\[.5em]
\inferrule{\text{第三部命題7と}\color{added}\text{促進の欲求を本人の本性へ}}
 {\mathrm{AimProduce}(h,e,t)}{\mathrm{SeeksFromNature}(h,e,t)}
\quad
\inferrule{\text{第三部命題7と}\color{added}\text{回避の欲求を本人の本性へ}}
 {\mathrm{AimRemove}(h,e,t)}{\mathrm{AvoidsFromNature}(h,e,t)}
\end{gathered}''','ThroughIIIEmbodied.IV19','Ethica/Closed/PracticalJudgments.lean')

edit('IV','命題20','IV.20',
r'''\begin{gathered}
\mathrm{FiniteDeterminate}(h)\to\mathrm{SameProfile}(h)\\
{}\land[\mathrm{Cap}(h)<\mathrm{Cap}(k)\to\mathrm{VirtRank}(h)<\mathrm{VirtRank}(k)]\\
{}\land[\mathrm{Neglect}(h)\to\mathrm{ImpotentInPreservation}(h)].
\end{gathered}''',
'第三部命題7が一致させるのは、その人の現実的本質の作用と自己保存の努力の作用である。保存する能力がより高ければ徳の順位が上がるという条件と、保存を怠ればその保存に無力だという条件を別々に置く。努力の度合いと保存能力を別々に定量化したり、保存以外の無力さを判定したりはしない。 同じ仕方で測った保存能力を徳の程度として読むなら、能力の比較を保てる。一方、あるとき保存に取り組まないことだけでは内在的な能力の低さは分からない。外に妨げられその行為では無力だという狭い読みと区別する。共通モデルでは、保存能力と徳の序列を同じ順位関数に割り当てた場合の比較を確認した。順位には強さの差の意味を持たせず、この割り当てを原文からの結論にはしない。 同じ二人のモデルでも、前から用いていた順位の対応で比較が通る。二人の尊厳や人としての価値を順位づけたものではない。',
r'''\begin{gathered}
\inferrule{\text{第三部命題7}}{\mathrm{FiniteDeterminate}(h)}{\mathrm{SameProfile}(h)}\\[.5em]
\inferrule{\color{added}\text{保存能力の順序を徳へ}}
 {\mathrm{Cap}(h)<\mathrm{Cap}(k)}{\mathrm{VirtRank}(h)<\mathrm{VirtRank}(k)}\\[.5em]
\inferrule{\color{added}\text{保存の怠りと当の無力}}
 {\mathrm{Neglect}(h)}{\mathrm{ImpotentInPreservation}(h)}
\end{gathered}''','ThroughIVVirtue.IV20','Ethica/Closed/PracticalVirtue.lean')

edit('IV','命題21','IV.21',
r'''\mathrm{FiniteDeterminate}(h)\land\mathrm{DesireWell}(h)
{}\to\mathrm{DesireActualLife}(h).''',
'よく生き、よく行おうとする欲望から、本人の現実的本質の作用を取る。第三部命題7で同じ作用を自己保存の努力へ移したうえで、その努力が同じ本人の現実の生を望むことを含むとする。存在や幸福の実現、また生を望むだけで幸福を望むという逆向きは述べない。 よく生きたいという欲望が成立するためには生きることが必要である。その必要条件がただちに別の意識的欲望になるわけではない。原文の欲望を当の自己保存の向きとして読む場合は、この区別だけでは推論を否定できない。共通モデルの当人について、既出の能動な作用からよく生きる欲望を取り、同じ作用を自己保存の努力として、現に生きようとする欲望を得た。 二人のモデルでは、一人目の能動106と二人目の能動111のそれぞれについて、同じ本人の努力を使う。片方の努力で他方の欲望を説明してはいない。',
r'''\begin{gathered}
\inferrule{\color{added}\text{よく生きる欲望と現実的本質}}
 {\mathrm{DesireWell}(h)}{\mathrm{OfEssence}(h,e)}\\[.5em]
\inferrule{\text{第三部命題7}}
 {\mathrm{FiniteDeterminate}(h)\quad\mathrm{OfEssence}(h,e)}{\mathrm{OfPersistence}(h,e)}\\[.5em]
\inferrule{\color{added}\text{同じ努力のうちの生への欲望}}
 {\mathrm{DesireWell}(h)\quad\mathrm{OfPersistence}(h,e)}{\mathrm{DesireActualLife}(h)}
\end{gathered}''','ThroughIVVirtue.IV21','Ethica/Closed/PracticalVirtue.lean')

edit('IV','命題22','IV.22',
r'''\begin{gathered}
\mathrm{FiniteDeterminate}(h)\land\mathrm{Virtue}(h,e)\land\mathrm{OfPersistence}(h,p)\\
{}\to\neg \mathrm{Prior}_h(e,p).
\end{gathered}''',
'第三部命題7が結ぶのは、ある作用が現実的本質に由来することと、自己保存の努力に由来することである。ある徳が自己保存の努力に先立つと仮定し、本人の本質がそれ自身に先立つという矛盾へ移る。ただし、同じ本質に属する二つの作用の構想上の順序を、その本質そのものの順序に移せることは補完である。 徳の立脚する本質と自己保存の努力の本質が同一で、問題の優先関係が同じ概念順序なら、徳を先に置くと同じ本質が自分自身に先立つ。時間上どちらが先に現れるかを示す証明ではない。 二人のモデルでは、それぞれの能動が徳に属し、本人の自己保存の作用に限れば、そのどれに対してもこの構想上の先行は成立しない。',
r'''\begin{gathered}
\inferrule{\text{第三部命題7と}\color{added}\text{徳と本質の同じ作用}}
 {\mathrm{FiniteDeterminate}(h)\quad\mathrm{Virtue}(h,e)}{\mathrm{OfPersistence}(h,e)}\\[.5em]
\inferrule{\color{added}\text{同じ本質への先行関係の移送}}
 {\mathrm{OfPersistence}(h,e)\quad\mathrm{OfPersistence}(h,p)\quad[\mathrm{Prior}_h(e,p)]}
 {\text{本人の本質がそれ自身に先立つ}}\\[.5em]
\inferrule{\color{added}\text{本質は自身に先立たない}}
 {\text{本人の本質がそれ自身に先立つ}}{\bot}
\end{gathered}''','ThroughIVVirtue.IV22','Ethica/Closed/PracticalVirtue.lean')

edit('IV','命題25','IV.25',
r'''\begin{gathered}
\mathrm{FiniteDeterminate}(h)\land\mathrm{PreservesOwn}(h,e)\land\mathrm{OfPersistence}(h,e)\\[-.2em]
  {}\to \neg\mathrm{UltimateOutside}(h,e,x),\\
\mathrm{FiniteDeterminate}(h)\land\mathrm{Virtue}(h,e)\land\mathrm{OfPersistence}(h,p)\\
{}\land[\mathrm{UltimateOutside}(h,e,x)\to\mathrm{Prior}_h(e,p)]
  \to\neg\mathrm{UltimateOutside}(h,e,x).
\end{gathered}''',
'二つの論証を分ける。第一の経路では第三部命題6・7を用い、他のものを最終目的とする同じ作用は本人の本質に由来しない、という補完を明示する。第二の経路では、他のものが最終目的なら自己保存の努力に構想上先立つと仮定し、命題22の系による非先行性で退ける。どちらも外的な手段の使用や、他者のためにも行為することを否定しない。 自己保存の努力が本人の本質から従うことと、本人が別の目的のために生きようとすることは両立しうる。その目的を表象することが、徳の第一次的な根拠の置換になると示さないかぎり、命題22の系の経路でも、外の目的を排除できない。共通モデルでは外の対象120を手段に使っても、自己保存に属する作用106がそれを最終目的とすることにはならない。これは外部の手段を使わないという主張ではない。',
r'''\begin{gathered}
\inferrule{\text{第三部命題6・7と}\color{added}\text{他の最終目的なら本人の本質から出ない}}
 {\mathrm{PreservesOwn}(h,e)\quad\mathrm{OfPersistence}(h,e)\quad[\mathrm{UltimateOutside}(h,e,x)]}
 {\mathrm{OfEssence}(h,e)\land\neg\mathrm{OfEssence}(h,e)}\\[.6em]
\inferrule{\text{命題22の系と反証}}
 {\mathrm{Virtue}(h,e)\quad\mathrm{OfPersistence}(h,p)\quad
  [\mathrm{UltimateOutside}(h,e,x)\to\mathrm{Prior}_h(e,p)]}
 {\neg\mathrm{UltimateOutside}(h,e,x)}
\end{gathered}''',
'ThroughIVVirtue.IV25 / IV25FromPriority','Ethica/Closed/PracticalConsequences.lean; ReasonedEnds.lean')

edit('IV','命題26','IV.26',
r'''\begin{gathered}
\mathrm{Human}(h)\land\mathrm{FiniteDeterminate}(h)\land\mathrm{ReasonDirects}(h,e)\\
{}\to\mathrm{OfPersistence}(h,e)\land\exists i\,[\mathrm{ThisEffortUnderstoodAs}(h,e,i)\land\mathrm{Understands}(h,i)],\\
\mathrm{FiniteDeterminate}(h)\land\mathrm{RationalUseful}(h,x)\to\mathrm{ContributesToUnderstanding}(h,x).
\end{gathered}''',
r'二つの結論を別に示す。理性に導かれるその作用について、命題22の系で自己保存の努力に由来することを確認し、同じ作用に十全な観念からの導出を当てる。第二部命題40でその結論の十全性を得て、理解の作用とする。後半は理性的に有用と判断されたものから理解への寄与を得る。その際、理解に寄与しなければ当の努力の外部の最終目的になる、という条件を置き、命題25を使う。逆向きに、役立つものをすべて当人が有用と判断するとは言わない。 外のものを最終目的にしないことから、有用な手段がすべて理解の増進に寄与するとは限らない。自分の身体を保つためだけに用いられ、理解を助けない手段を排除するには、理性が有用と判断するすべての手段を、当の理解の目的に結びつける条件が要る。共通モデルでは、共通概念から第二部命題40で導く観念の様態が作用106に対応する。身体4が理解に寄与する経路は確認できる一方、別の外的手段120も理解に寄与するとまでは言えない。 同じ共通モデルで、観念 $i=\mathrm{inr}(4)$ が作用106を生み、導出 $[i]$ から十全な観念 $\mathrm{inr}(6)$ が従う。第二部命題40と本部命題23・22の系から、作用106が保存の努力に属することと、導出の結論が十全であることを同時に得る。観念を共有しても、その理解が当の作用の目的だったとは限らない。作用7は、この因果の条件を満たさない。',
r'''\begin{gathered}
\inferrule{\text{命題22の系と理性の適用}}
 {\mathrm{Human}(h)\quad\mathrm{FiniteDeterminate}(h)\quad\mathrm{ReasonDirects}(h,e)}
 {\mathrm{OfPersistence}(h,e)}\\[.55em]
\inferrule{\text{第二部命題40と}\color{added}\text{十全な観念を理解として扱う}}
 {\inferrule{\color{added}\text{同じ努力を十全な導出へ結ぶ}}
 {\mathrm{ReasonDirects}(h,e)\quad\mathrm{OfPersistence}(h,e)}
 {\text{十全な前提から当の作用を表す観念 }i\text{ を導く}}}
 {\mathrm{ThisEffortUnderstoodAs}(h,e,i)\land\mathrm{Understands}(h,i)}\\[.55em]
\inferrule{\text{命題25による反証}}
 {\inferrule{\color{added}\text{役立たなければ外部の最終目的}}
 {\inferrule{\color{added}\text{理性的な判断を同じ努力に置く}}
 {\mathrm{RationalUseful}(h,x)}{\text{同じ自己保存の作用における有用性}}\quad
 [\neg\mathrm{ContributesToUnderstanding}(h,x)]}{\mathrm{UltimateOutside}(h,e,x)}}
 {\mathrm{ContributesToUnderstanding}(h,x)}
\end{gathered}''',
'ThroughIVAgency.IV26RationalEffort / ThroughIVVirtue.IV26','Ethica/Closed/ReasonedEnds.lean; PracticalConsequences.lean')

edit('IV','命題27','IV.27',
r'''\begin{gathered}
\mathrm{Human}(h)\land\mathrm{FiniteDeterminate}(h)\land G(g)\to\\
 [\mathrm{Good}(h,y)\to\mathrm{ContributesToUnderstanding}(h,y)]\\
 {}\land[\mathrm{Bad}(h,y)\to\mathrm{ImpedesUnderstanding}(h,y)] .
\end{gathered}''',
r'善について、確かな評価に対応する当の対象をとらえる理性的な観念をまず指定する。第二部命題41は理性的観念が真であることを、命題43は本人がその真なる観念を反省することから確実性を与える。確信しているというだけで理性的な観念だとする逆は使わない。悪については、同じ妨害される善が理解に役立つことを先に示し、その同じ妨害関係から理解の阻害へ移る。共通モデルでは、身体4に関する既知の助けに対する妨害を108に限り、妨害が知られている場合にだけ理解の阻害として認めた。同じ人が別に得た十全な観念まで消えるとは言えない。 命題26と同じく、観念 $\mathrm{inr}(4)$ から作用106と観念 $\mathrm{inr}(6)$ への二つの経路を取る。この観念の評価対象は身体4に限る。外的手段120を同じ対象に読み替えることはできない。このモデルで108を理解の阻害と判定するには、実際に妨げることと、その妨げを確かに知ることの両方が必要である。どちらの条件を外しても、導出した観念の十全性は変わらない。',
r'''\begin{gathered}
\inferrule{\text{第二部命題41・43と}\color{added}\text{善を判断した同じ対象の理性的観念}}
 {\mathrm{Good}(h,y)}{\text{その対象を評価する観念を同じ本人が確かに知る}}\\[.55em]
\inferrule{\text{命題26と}\color{added}\text{確かな評価を理性的な有用判断へ}}
 {\text{同じ対象の確かな評価}}{\mathrm{ContributesToUnderstanding}(h,y)}\\[.55em]
\inferrule{\color{added}\text{その善の妨害から理解の阻害へ}}
 {\text{理解に役立つ同じ善 }z\quad\text{当の対象 }y\text{ が }z\text{ を妨げる}}
 {\mathrm{ImpedesUnderstanding}(h,y)}
\end{gathered}''',
'ThroughIVAgency.IV27 / IV27Positive','Ethica/Closed/CertainUtility.lean')

edit('IV','命題28','IV.28',
r'''\begin{gathered}
\mathrm{Human}(h)\land\mathrm{FiniteDeterminate}(h)\to\exists g,i,e\,
 [G(g)\land\mathrm{Obj}(i)=\mathrm{exists}(g)\land\mathrm{Good}(h,\mu(i))\\
{}\land\mathrm{Virtue}(h,e)\land\mathrm{EffectTarget}(h,e,g)\\
{}\land(\forall x\, [\mathrm{Good}(h,x)\to x\preceq^{\rm good}_h\mu(i)])\\
{}\land(\forall x\, [\mathrm{Virtue}(h,x)\land(\exists y\,\mathrm{EffectTarget}(h,x,y))
   \to x\preceq^{\rm virtue}_h e])].
\end{gathered}''',
'神そのもの、神を知る観念の様態、その観念に由来する能動的な作用を分ける。同じ神を対象とする十全な認識が本人にあり、その認識が本人にとって善であることは補完である。第一部命題15は神への依存を述べるが、依存関係だけで理解の順位は決まらない。理解の比較から善の比較と徳の比較への移行も別々に置く。徳の比較は認識対象を持つ徳に限り、最高のものが一つしかないとは主張しない。 他のものが存在し理解されるために神を要することと、神についての認識がそれ以外の認識より有用であることは別である。神が最も高い理解の対象であるという属性から、当の対象を理解する力や善の順位に移るには比較が要る。共通モデルでは、第一部命題15の依存と、共通する神の側面の認識を保っても、神を直接対象にする観念の様態がこの人にとって善だという前提は得られない。最高という比較に入る前に必要な条件が一つ足りない。 さらに、神の存在を対象とする十全な観念と、身体4の本質を対象とする十全な観念を同じ人に保ったまま、比較だけを変えられる。対象が実体かどうかで比べると前者が上界になるが、同じ観念どうしだけを比較可能とする順序では最大の候補がない。したがって、神への依存から善や徳の順位を得るには、それぞれの比較をつなぐ根拠が別に要る。 この記録では、神の存在を対象とする観念が十全でも実践的な善にはならない。そのため、その観念を実践的な善とする補完SB-IV-28aは、この記録に載せられない。残りの比較条件を個別に否定したわけではない。 別経路では、実践的な善の条件を変更せず、比較するものを各人が現に知覚する十全な観念に限った。同じ神の観念が二人それぞれの比較で最上位にあり、それぞれ異なる徳の作用を生む。全ての善や徳を比較した結論ではない。',
r'''\begin{gathered}
\inferrule{\text{第一部命題15と}\color{added}\text{同じ神についての善である認識}}
 {\mathrm{Human}(h)\quad \mathrm{FiniteDeterminate}(h)}
 {\text{神 }g\text{ の十全な観念 }i\quad\mathrm{Good}(h,\mu(i))}\\[.55em]
\inferrule{\text{第三部命題1・本部命題23と}\color{added}\text{認識作用の対象は同じ神}}
 {\text{同じ十全な観念に由来する作用 }e}{\mathrm{Virtue}(h,e)\land\mathrm{EffectTarget}(h,e,g)}\\[.55em]
\inferrule{\text{第一部命題15と}\color{added}\text{神への依存と理解の比較}}
 {\text{比較される認識の現実の対象 }y\text{ が神に依存}}{y\preceq^{\rm understanding}_h g}\\[.55em]
\inferrule{\text{命題27と}\color{added}\text{認識対象から善の比較へ}}
 {y\preceq^{\rm understanding}_h g\quad \text{理解への寄与}}{x\preceq^{\rm good}_h\mu(i)}
 \quad
\inferrule{\color{added}\text{認識対象から徳の比較へ}}
 {y\preceq^{\rm understanding}_h g\quad\text{同じ認識対象の作用}}{x\preceq^{\rm virtue}_h e}
\end{gathered}''',
'ThroughIVAgency.IV28','Ethica/Closed/HighestCognition.lean')

edit('IV','命題29','IV.29',
r'''\begin{gathered}
\Gamma_{29}(g,h,x,a,b,w,n)\to\\
[\forall o\,(\mathrm{AtRespect}(h,x,o)\land(\mathrm{Aids}\lor\mathrm{Restrains})(h,x,o)\to\mathrm{Shares}(h,x,o))]\\
{}\land[(\mathrm{Good}(h,x)\lor\mathrm{Bad}(h,x))\to\exists o\,\mathrm{Shares}(h,x,o)] .
\end{gathered}''',
'人間の同じ作用への寄与を、第二部命題6の属性による原因の範囲で調べる。同じ属性で考えられることと、同じ作用のかぎりで本性に重なるところがあることは別であり、後者への移行を補完にした。別に、第一部命題28が与える有限の先行原因の鎖を証明に含めた。そこで任意の先行原因を当の対象と同一にするのではなく、当の働きを鎖の中で特定する条件を置く。善悪が作用上の助けまたは阻害を伴うという接続も明示する。 作用と同じ属性でしかその原因を求められないという第二部命題6を認めれば、まったく異なる属性にしか属さないものは、同じ作用の力を変えられない。二つの個物が同じ属性で説明されることと、特定の働きが一致することは同じではない。共通モデルでは108が身体4の作用に関与し、身体4は人3にとって善となる。しかし、この善を人3の存在そのものの形式的原因に置き換えると、原因を延長の属性に置くことになり、第二部命題6と両立しない。身体に生じる作用と、精神が存在することを別にしなければならない。 共通モデルで、対象108が身体4の作用に寄与し、延長のもとで身体4の存在は形式的に説明されるが、精神3の存在はそうではない。身体の作用の担い手を精神の存在に置き換えない。 第二部命題2を、外的原因と当の身体とがともに延長の様態であることに適用し、同じ属性に属することを得る。実例ではこの属性の共有と、身体に及ぶ認識済みの妨げが両立した。属性の共有だけを命題30の「本性を共有する点」に読み替えることはできない。 同じ二人の記録でも、身体に関する善と害の双方に、当の身体へ及ぶ作用を与えた。この経路と、相手が新たに十全な観念を得るという認識上の利益とは別であり、一方の証拠を他方に使わない。 身体に作用する実際の原因と、存在と作用の両方を条件とする有限因果鎖の先行項も区別する。身体4の二つの作用には、それぞれ108と120が原因として登録されているが、有限因果鎖の直前の項はどちらも108である。先行項があることだけから、当の作用に関わる120を選ぶことはできない。旧来の一致を前提とする命題29〜31の補完4条も、この記録には一括で載せられない。',
r'''\begin{gathered}
\inferrule{\text{第一部命題28と}\color{added}\text{有限の因果鎖の同じ寄与}}
 {\text{本人の有限な作用}\quad\text{当の対象の寄与}}
 {\text{その有限の先行原因に当の対象を特定}}\\[.5em]
\inferrule{\text{第二部命題6と}\color{added}\text{作用を同じ属性の原因へ}}
 {\text{同じ作用で助けるか阻害する}}{\text{同じ属性}}\\[.5em]
\inferrule{\color{added}\text{同じ属性から関わる本性の共通性}}
 {\text{同じ属性}\quad\mathrm{AtRespect}(h,x,o)}{\mathrm{Shares}(h,x,o)}\\[.5em]
\inferrule{\color{added}\text{評価と同じ作用の増減}}{\mathrm{Good}(h,x)\lor\mathrm{Bad}(h,x)}
 {\exists o\, [\mathrm{AtRespect}(h,x,o)\land(\mathrm{Aids}\lor\mathrm{Restrains})(h,x,o)]}
\end{gathered}''','ThroughIVAgency.IV29 / IV29Power','Ethica/Closed/SharedUsefulness.lean')

edit('IV','命題30','IV.30',
r'''\begin{gathered}
[\mathrm{Shares}(h,x,o)\to\neg\mathrm{BadAt}(h,x,o)]
{}\land[\mathrm{BadAt}(h,x,o)\to\mathrm{OppositeAt}(h,x,o)] .
\end{gathered}''',
'害をもたらさないという結論は、同じ作用のかぎりで共通する部分についてであり、同じ個物が別の面で害をもたらさないという意味ではない。共通性を通じて害するなら、当の共通のはたらきの担い手が内部から破壊されるとする条件を置いて第三部命題4を使う。害における対立の側も、抑制一般を破壊と同義にせず、第三部命題5が適用できる破壊の関係に移す段を示した。 同じ能力を持つ二人のうち一人のその能力が他方の同じ能力の働きを妨げても、一人の能力が自分自身を破壊するとは限らない。共通する種類から同一の担い手の自己破壊へ進むには、作用の担い手と失われる力を同定する条件が要る。共通モデルでは身体4と108に共通する特徴があり、108が身体4への助けを妨げることを知る場合も表せる。しかし108は身体4の内部に属さず、身体4を破壊しない。同じ特徴を持つというだけでは、妨害を同じものの内部での自己破壊に移せない。 同じ記録を詳しく調べると、108にはどの個体についても破壊の辺がない。一方で、別の身体112に外物116が作用し、その同じ身体を破壊すると記録された例がある。ここでは第三部命題4・5から、116が112の内に属さず、両者が対立することを示せる。この結論を身体4への妨害に移せない。また、破壊の辺はここで用いた論理的関係であり、時間上いつ身体が消えるかを決めない。',
r'''\begin{gathered}
\inferrule{\text{第三部命題4}}{\inferrule{\color{added}\text{共通の担い手の内部からの破壊}}
 {\mathrm{Shares}(h,x,o)\quad[\mathrm{BadAt}(h,x,o)]}{\exists y\,[E(y)\land\mathrm{Destroys}(x,y)\land\mathrm{Within}(x,y)]}}{\bot}\\[.55em]
\inferrule{\text{第三部命題5と}\color{added}\text{害の範囲に対立を移す}}
 {\mathrm{BadAt}(h,x,o)\quad\text{同じ害の範囲における破壊の関係}}{\mathrm{OppositeAt}(h,x,o)}
\end{gathered}''','ThroughIVAgency.IV30','Ethica/Closed/SharedUsefulness.lean')

edit('IV','命題31','IV.31',
r'\mathrm{FiniteDeterminate}(x)\land\mathrm{Agrees}(h,x,o)\to\mathrm{GoodAt}(h,x,o).',
'一致すれば害がないことだけでは、善だとは言えない。第三部命題6で相手の実際の自己保存の努力を得て、それが当の一致した面でもこちらの保存に資するとする条件を加える。善でも悪でもないものは同じ面で保存に資さないという補完を用いて反証する。本文の「本部公理3」という参照は、現存する第四部の唯一の公理とそのまま同一視しない。 共通モデルでは延長属性の共有と、その同じ外物が妨げとなることが両立する。そのため属性の共有だけを、本命題でいう一致に読み替えない。この検査は引用公理の異読を解消しない。 別の事例では、身体4の同じ作用を生む原因として身体4自身と外物120の両方がある。120には自己保存の努力もあり、両者は延長を共有する。それでも120の働きが人3自身の保存に資するという条件は得られない。身体4では、その同じ本人の保存への寄与と、その有用性を確かに知る条件を確認してから善を導いた。',
r'''\begin{gathered}
\inferrule{\text{命題30と}\color{added}\text{一致する同じ面で共通}}
 {\mathrm{Agrees}(h,x,o)}{\neg\mathrm{BadAt}(h,x,o)}\\[.5em]
\inferrule{\color{added}\text{一致する保存の作用を移す}}
 {\inferrule{\text{第三部命題6と}\color{added}\text{相手の自己保存の作用}}
 {\mathrm{FiniteDeterminate}(x)}{\mathrm{ServesConservation}(x,x,o)}\quad\mathrm{Agrees}(h,x,o)}
 {\mathrm{ServesConservation}(h,x,o)}\\[.5em]
\inferrule{\color{added}\text{善でも悪でもないなら寄与しない}}
 {[\neg\mathrm{GoodAt}(h,x,o)]\quad\neg\mathrm{BadAt}(h,x,o)\quad\mathrm{ServesConservation}(h,x,o)}{\bot}
\end{gathered}''','ThroughIVAgency.IV31','Ethica/Closed/SharedUsefulness.lean')

edit('IV','命題31の系','IV.31c',
r'''\begin{gathered}\Gamma_{31c}(g,h,x,a,b,o,w,n)\to
[\mathrm{GoodAt}(h,x,o)\leftrightarrow \mathrm{Agrees}(h,x,o)]\\[.4em]\left[(\exists o\,\mathrm{Agrees}(h,x,o))\land(\exists r\,\mathrm{Agrees}(h,y,r))\right]\to\\\bigl[\mathrm{AgreementDegree}(h,x)\le\mathrm{AgreementDegree}(h,y)\\[-.2em]
{}\leftrightarrow\ \mathrm{UsefulnessDegree}(h,x)\le\mathrm{UsefulnessDegree}(h,y)\bigr].\end{gathered}''',
'同じ働きの同じ側面について、善であることと本性において一致することを両方向で示す。逆向きでは、善に実際の働きがあるなら命題29の経路で共通性を得る。共通性があるのに一致しないなら同じ面で対立しているという追加の区分を用い、当の面で善であることと矛盾させる。程度の比較は別の宣言で示す。自然数で表された合致と有用性の順序の保存を補完とした場合の同値であり、程度を表す尺度そのものを導出するのではない。 別経路では、作用を指定しない善の評価と、特定の作用が当の人の保存に資することを分けた。このモデルで人3にとって善い対象には、その寄与を示す作用が少なくとも一つある。しかし、同じ身体4が同じ人の二つの作用に寄与しても、保存の条件を満たすのは一方だけである。善の評価をもう一方の作用に移すことや、寄与の程度を順位づけることは、この別経路からは出ない。',
r'''\begin{gathered}
\inferrule{\text{命題31}}{\mathrm{Agrees}(h,x,o)}{\mathrm{GoodAt}(h,x,o)}\\[.55em]
\inferrule{\text{命題29と}\color{added}\text{同じ面で善なら作用上の寄与}}
 {\mathrm{GoodAt}(h,x,o)}{\mathrm{Shares}(h,x,o)}\\[.55em]
\inferrule{\color{added}\text{対立なら同じ面で善ではない}}
 {\inferrule{\color{added}\text{同じ面で共通だが不一致なら対立}}
 {\mathrm{Shares}(h,x,o)\quad[\neg\mathrm{Agrees}(h,x,o)]}{\mathrm{OppositeAt}(h,x,o)}
 \quad\mathrm{GoodAt}(h,x,o)}{\bot}\\[.5em]
\inferrule{\color{added}\text{合致から弱い有用性の順序}}
 {\mathrm{AgreeDeg}(h,x)\le\mathrm{AgreeDeg}(h,y)}{\mathrm{UsefulDeg}(h,x)\le\mathrm{UsefulDeg}(h,y)}\\[.5em]
\inferrule{\text{反証と}\color{added}\text{合致から厳密な有用性の順序}}
 {[\mathrm{AgreeDeg}(h,y)<\mathrm{AgreeDeg}(h,x)]}{\mathrm{UsefulDeg}(h,y)<\mathrm{UsefulDeg}(h,x)}
\end{gathered}''','ThroughIVAgency.IV31c / EthicaPartIV.Extended.IV31cRanks','Ethica/Closed/SharedUsefulness.lean; Ethica/PartIV/Agreement.lean')

edit('IV','命題32','IV.32',
r'''\begin{gathered}
\mathrm{FiniteDeterminate}(h)\land\mathrm{AgreementAtEffect}(h,x,o,e)\\
{}\land\mathrm{Suffers}(h,e)\to\neg\mathrm{Agrees}(h,x,o).
\end{gathered}''',
'同じ作用について、力が一致することを能動に結びつける場合に限って、受動との両立を退ける。単に同じものを欠くことは力の一致ではない。また、別の作用における二人の一致まで排除するわけではない。 人が同じ外的事情に依存することは、その事情に依存するという点だけから、同じ内在的な力を持つことにはならない。この限定では受動にあることから本性の一致を結論しない。二人に共通の力が一切ないという主張ではない。共通モデルでは、同じ人の受動5はその人自身の保存の努力から出ず、能動106は保存の努力に属する。関わる二つの外的な身体に共通の特徴があることとは両立する。 同じ二人の記録では、受動5を人3の保存の根拠にできない一方、同じ十全な観念が人3の能動106と人107の能動111を生み、それぞれが本人の保存の努力に属する。受動と両立しないのは、その同じ作用を能動として説明することであって、二人が別の作用で同じ認識に基づくことではない。',
r'''\begin{gathered}
\inferrule{\text{第三部命題7と}\color{added}\text{一致が同じ保存作用の力をもつ}}
 {\mathrm{AgreementAtEffect}(h,x,o,e)\quad[\mathrm{Agrees}(h,x,o)]}{\mathrm{OfEssence}(h,e)}\\[.5em]
\inferrule{\text{第三部定義1・2と}\color{added}\text{同じ本質の正の作用を能動とする}}
 {\mathrm{OfEssence}(h,e)\quad\mathrm{Suffers}(h,e)\quad\mathrm{AgreementAtEffect}(h,x,o,e)}{\bot}
\end{gathered}''','ThroughIVAgency.IV32','Ethica/Closed/PassiveDisagreement.lean')

edit('IV','命題33','IV.33',
r'''\Gamma_{33}(h,k,g,e,t,u)\to
[\mathrm{DiffersInResponse}(h,k,e,t)\land\mathrm{VariesToward}(h,e,t,u)].''',
'第三部命題51を、同じ対象に出会う二人の同じ時刻の場合と、一人について時刻を変える場合に使う。それぞれ、身体状態の対比と、応答を当の受動へ結びつける条件が要る。比較されるのはその対象に関わる受動の面であり、本人の本質全体が入れ替わるとは言わない。命題56にある感情種と対象種の数の対応までは、この経路で用いない。 同じ外物への応答が異なる場合、その応答を含む当の状態は異なる。第三部命題56による感情の全分類を再度証明する必要はない。本性の違いは当の受動に現れた作用の違いとして読み、本人の本質そのものが変わるとはしない。 一人の事例では、身体的特徴の共有と受動が両立する。二人に広げた同じ対象領域では、外物120から一人目の身体4へは直接、二人目の身体112へは外物116を介して作用する経路がある。また、二人に受動5・109がそれぞれ存在する。ただし二人目で観念から生じると登録された作用は能動111に限られ、受動109を生む観念はない。したがって、二つの受動が当の外物への反応だとはまだ言えない。共通の遠因、受動の存在、当の反応の由来を分ける。 別経路では、人・外物・身体・作用・時点・観念・効果・反応の向きを一つの記録でそろえる。その観念が実際に当の効果を生み、十全でないなら、第三部命題1からその効果が受動だと示せる。二人の反応の向きが違うこと自体は、別途確認が要る。現行モデルでは、二人目についてこの記録を構成できない。',
r'''\begin{gathered}
\inferrule{\text{第三部命題51：同じ対象の二つの比較}}
 {\text{同時刻で二人の身体の差と、同じ人の異時刻の身体の差}}{\text{二つの比較における応答の差}}\\[.6em]
\inferrule{\color{added}\text{同時刻の応答差を当の受動に移す}}
 {\text{同じ対象への二人の応答差・同じ受動への帰属}}{\mathrm{DiffersInResponse}(h,k,e,t)}\\[.5em]
\inferrule{\color{added}\text{異時刻の応答差を当の受動に移す}}
 {\text{同じ対象への一人の応答差・同じ受動への帰属}}{\mathrm{VariesToward}(h,e,t,u)}
\end{gathered}''','ThroughIIIEmbodied.IV33','Ethica/Closed/PassiveDisagreement.lean')

edit('IV','命題34','IV.34',
r'''\Gamma_{34}(h,k,e,f,y,p,t,o)\to
 [\mathrm{SadOrientation}(h,k,t)\land\mathrm{OppositeAt}(h,k,o)].''',
'原文のいくつかの事例のうち、ここでは嫌うものに似た特徴を別の人に認める経路を示す。第三部命題16を直接使い、共通の特徴は連想のきっかけであって悲しみの実際の原因そのものではないことを保つ。そのように生じた悲しみが当の受動を構成し、同じ面での害に当たるという条件を置いて、第四部命題30から対立を得る。対立が必ず生じるとも、相互の憎しみが必ず起きるとも言わない。 相互に憎んでも、一方がより大きな害を恐れれば、第三部命題39に従って当の害を加えようとする実践は妨げられうる。恐れで妨げられない例を選べば相互の対立は可能なので、この例は命題の存在的結論を否定せず、引用の適用条件を示す。 共通モデルでは同じ対象108への喜びと悲しみが一人のうちに両立する。二人が互いに対立する事例ではない。',
r'''\begin{gathered}
\inferrule{\text{第三部命題16}}
 {\text{共通の特徴をきっかけとして相手を見る}}
 {\mathrm{SadOrientation}(h,k,t)}\\[.5em]
\inferrule{\text{命題30と}\color{added}\text{連想の悲しみを同じ受動の害へ}}
 {\mathrm{SadOrientation}(h,k,t)\quad\text{当の受動への同定}}
 {\mathrm{OppositeAt}(h,k,o)}
\end{gathered}''','ThroughIIIEmbodied.IV34BySimilarity','Ethica/Closed/PassionOpposition.lean')

edit('IV','命題34の備考','IV.34s',
r'''\Gamma_{34s}(h,k,x,p,o,r)\to
 [\neg\mathrm{BadAt}(h,k,o)\land\mathrm{OppositeAt}(h,k,r)].''',
'同じ物事を愛するという面と、その所持が一方に限られ、他方が失ったと感じる面を分ける。前者では共通の面における害を、後者では同じ面における対立を、それぞれ命題30で判定する。二つの面を同じとみなした矛盾ではない。',
r'''\begin{gathered}
\inferrule{\text{命題30と}\color{added}\text{同じものを愛する面は共有}}
 {\text{同じものを愛する面 }o}{\neg\mathrm{BadAt}(h,k,o)}\\[.55em]
\inferrule{\text{命題30と}\color{added}\text{所持と喪失による別の面の害}}
 {\text{一方だけが所持し他方が失ったと見る面 }r}{\mathrm{OppositeAt}(h,k,r)}
\end{gathered}''','ThroughIIIEmbodied.IV34s','Ethica/Closed/PassionOpposition.lean')

edit('IV','命題35','IV.35',
r'''\Gamma_{35}(g,h,k,x,a,b,o,i,j,w,n)\to
 [\mathrm{GoodAt}(h,x,o)\land\mathrm{Agrees}(h,k,o)].''',
'二人について、同じ働きの面で理性に導く観念を指定し、第二部命題41からその真を得る。観念が真であるだけでは相手の産出物が自分にとって善いとは言えないので、この対応を補完する。同じ面に限って命題31の系から善い産出物との一致を導き、別の補完によって産出した相手との一致を得る。人間全体の一致や、任意の理性的生活がこのような産出物を常に持つことは導かない。第三部命題3と本部命題19を経由する原文の経路をそのまま再現したものではない。 ある人にとって役立つという真の判断から、それが同じ面で他のすべての人にも役立つとは従わない。第四部命題31の系が同じ人にとっての有用性と一致を結ぶとしても、本人から全員への量化の移動を認める共通の条件が別に要る。 理性に導かれる一人の行為と身体の有用さを確かめたが、旧来の一致の接続条件はこのモデルでは同時に成立しない（命題29参照）。二人を置いた拡張例では、共通の十全な認識と、第二の人が思惟のうちで生じさせる有限な作用が両立する。その産出物は第一の人の身体に直接作用する原因ではない。認識上の善と身体上の有用さの根拠は異なる。別経路では、第二部命題47で得た同じ十全な観念が、第三部命題1と第四部命題23・24を通じ、二人の異なる能動とそれぞれの徳に結びつくことを確かめた。共通の認識にもとづく一致であって、人間全体についての一致ではない。第二の人の思惟上の産出物を第一の人の有限な作用の直前原因とする条件も、このモデルでは成り立たない。',
r'''\begin{gathered}
\inferrule{\text{第二部命題41と}\color{added}\text{同じ働きにおける第二種の認識}}
 {\text{二人をこの働きで導く観念 }i,j}
 {\mathrm{True}(i)\land\mathrm{True}(j)}\\[.5em]
\inferrule{\color{added}\text{真の理性的観念と産出物の善}}
 {\mathrm{True}(i)\quad\mathrm{True}(j)\quad\text{相手 }k\text{ の産出物 }x}
 {\mathrm{GoodAt}(h,x,o)}\\[.5em]
\inferrule{\text{命題31の系}}
 {\mathrm{GoodAt}(h,x,o)}{\mathrm{Agrees}(h,x,o)}\\[.5em]
\inferrule{\color{added}\text{産出物との一致を産出者へ}}
 {\mathrm{Agrees}(h,x,o)\quad\text{相手 }k\text{ の産出物 }x}
 {\mathrm{Agrees}(h,k,o)}
\end{gathered}''','ThroughIVAgency.IV35','Ethica/Closed/RationalAgreement.lean')

edit('IV','命題35の系1','IV.35c1',
r'''\Gamma_{35c1}\to U(h,y)\le U(h,k).''',
'命題35を使い、理性に導かれた相手との一致を当の面で示す。別の比較対象にも一致する面がある場合に限り、理性的な相手の一致度がそれ以上であることを補完前提として、有用性の順位を得る。比較できない対象や同順位の対象を排除しない。順位は実測値ではない。',
r'''\begin{gathered}
\inferrule{\text{命題35}}{\text{同じ働きでの理性と相手の産出物}}{\mathrm{Agrees}(h,k,o)}\\[.5em]
\inferrule{\color{added}\text{比較範囲内の一致度の上界}}
 {\mathrm{Agrees}(h,k,o)\quad\mathrm{Agrees}(h,y,r)}
 {A(h,y)\le A(h,k)}\\[.5em]
\inferrule{\color{added}\text{合致から弱い有用性の順序}}
 {A(h,y)\le A(h,k)}{U(h,y)\le U(h,k)}
\end{gathered}''','ThroughIVAgency.IV35c1','Ethica/Closed/RationalAgreement.lean')

edit('IV','命題35の系2','IV.35c2',
r'''\Gamma_{35c2}\land\mathrm{Cap}(h)<\mathrm{Cap}(k)\to U(p,h)\le U(p,k).''',
'命題20が与えるのは、自己保存の能力から徳への順位である。比較相手は双方と理性的に一致し、双方を考えるのに同じ理性的観念を用いる。そこで徳から一致度への補完と、一致度から有用性への補完を別々に用いる。自己利益の追求一般が共同の利益を最大にするとは言わず、三人の相互性全体や前の系をここから導いてはいない。',
r'''\begin{gathered}
\inferrule{\text{命題20}}
 {\mathrm{Cap}(h)<\mathrm{Cap}(k)}
 {\mathrm{VirtRank}(h)<\mathrm{VirtRank}(k)}\\[.5em]
\inferrule{\color{added}\text{徳の順位を同じ比較者への一致度へ}}
 {\mathrm{VirtRank}(h)<\mathrm{VirtRank}(k)\quad\text{同じ比較者の理性的な一致}}
 {A(p,h)\le A(p,k)}\\[.5em]
\inferrule{\color{added}\text{合致から弱い有用性の順序}}
 {A(p,h)\le A(p,k)}{U(p,h)\le U(p,k)}
\end{gathered}''','ThroughIVAgency.IV35c2','Ethica/Closed/RationalAgreement.lean')

edit('IV','命題36','IV.36',
r'''\begin{gathered}
\Gamma_{36}(h,k)\to \exists g,i,j\,[\mathrm{God}(g)\land
 \mathrm{HighestAt}(h,g,i)\land\mathrm{HighestAt}(k,g,j)\\
{}\land\mathrm{JointAccess}(h,k,g)\land\mathrm{EqualEligibility}(h,k,g)].
\end{gathered}''',
'命題28は二人それぞれの最高善を与える。第一部命題14の系1でその対象が同じ神だと示す。第二部命題47によって二人はこの神の本質を十全に捉える観念を持つが、その観念は最高善を表す観念と数的に同じとは限らない。共同で享受できることと、その資格に差がないことを別々の補完で扱う。二人の享受の実現や強さの等しさを示す式ではない。 同じ対象を知ることを一方が奪わないことと、人ごとに実際に生じる喜びの程度が同じこととは別である。原文は等しく享受しうるという可能性を語るため、実現した程度の相違だけではその主張に反しない。 二人を置いた拡張例では、神の存在と本質を表す観念を分け、同じ神に関わる十全な観念に二人とも接近できる場合を検査した。この接近は追加の条件であり、身体についての命題13を壊さない。さらに、実在する十全な知覚だけを認識上の善とし、実体を対象とする観念を上位に置く比較では、同じ神の観念が二人ともに最上位となる。他方の精神だけが知覚する別の十全な観念もあり、同じ最上位の対象を持つことから認識の幅や享受の強さの等しさは出ない。同じ二人の記録で、修正した第二部命題47と命題3を結んだ。神の存在を表す観念と本質を表す観念は別だが、どちらも同じ実体を対象とするため、この比較では同率の最上位になる。共通の最高の対象を持つことは、最上位の観念が数的に一つであることを意味しない。身体的・実践的な善全体を含む順位や、原文の等しい享受の資格は、この限定した比較では検証していない。',
r'''\begin{gathered}
\inferrule{\text{命題28と第一部命題14の系1}}
 {\text{二人の最高善の観念 } i,j}{\mathrm{HighestAt}(h,g,i)\land \mathrm{HighestAt}(k,g,j)}\\[.5em]
\inferrule{\text{第二部命題47と}\color{added}\text{同じ神の認識を共同で享受できる}}
 {\text{同じ神 }g\text{ の本質を十全に捉える二つの観念}}
 {\mathrm{JointAccess}(h,k,g)}\\[.5em]
\inferrule{\color{added}\text{同じ最高善への共同の接近から等しい享受の資格へ}}
 {\mathrm{HighestAt}(h,g,i)\quad \mathrm{HighestAt}(k,g,j)\quad\mathrm{JointAccess}(h,k,g)}
 {\mathrm{EqualEligibility}(h,k,g)}
\end{gathered}''','ThroughIVAgency.IV36','Ethica/Closed/CommonHighestGood.lean')

edit('IV','命題37','IV.37',
r'''\begin{gathered}
\Gamma_{37}(g,h,k,x,e,o)\to\mathrm{WantsOther}(h,k,x)\\
{}\land\forall a,b\,[\mathrm{KnowsAt}(h,g,a)\land\mathrm{KnowsAt}(h,g,b)\land a<b\\
{}\to d_{h,k,x}(\iota_{h,k,x}(a))<d_{h,k,x}(\iota_{h,k,x}(b))].
\end{gathered}''',
'命題26で同じ理性的な努力が理解に向かうことを示す。努力の目的となる善を固定し、相手と一致する面でその善を共有できるという補完と、自分に欲する同じ善を相手にも欲するという補完を分けた。善の獲得までは結論しない。欲望の比較は同じ神・相手・善に絞り、認識から作用への比較と作用から欲望への比較を、第三部命題37の比較形式でつなぐ。命題35の系1が行う有用性の順位はこの局所経路の前提ではない。 理性的に生きる仲間が有用であることから、個々の相手について同じ善を求めるには対象と範囲の条件が要る。また神の認識が増すことから、他者にその善を願う欲望が必ず強まることは従わない。別証の愛の経路は、この主証明の追加根拠には数えない。 原文の主証明では、行為者は相手も理性に従って生きるよう努める。相手は最初から理性的に行為していなくてよい（CNR 6868–6875行）。Leanのこの経路にも相手の理性的行為を要求する引数はないが、一致は別の前提である。二人を置いた拡張例では、相手の理性的行為を置かず、行為者の既証明の理性的行為に、同じ善を相手に向ける計画を加えた。二人が同じ善を認識できるままでも、その計画を外せば、相手への関心は出ない。 さらに同じ二人について、共通の十全な観念にもとづく能動を両方に認めても、計画の有無だけを変えると、その善を相手に向ける行為がある場合とない場合を区別できる。相手がその善を実際に得ることは、どちらの場合も示していない。 同じ神の観念を相手に向ける計画があっても、その相手はすでに当の観念を知覚しているため、新たに得たとは言えない。これとは別に、自分の身体の本質を表す観念には、条件を加えた場合に限って新たに接近する。これは二つの認識条件を比較した結果で、行為者の計画がその変化を引き起こしたことや、現実の時間内で変化が起きたことを示さない。',
r'''\begin{gathered}
\inferrule{\text{命題26と}\color{added}\text{同じ理性的な目的を共有できる}}
 {\text{当の善への理性的努力}\quad\text{相手との一致}}
 {\mathrm{Shareable}(h,k,x)}\\[.5em]
\inferrule{\color{added}\text{自分に欲する同じ善を相手にも欲する}}
 {\mathrm{Shareable}(h,k,x)\quad\mathrm{WantsSelf}(h,x)}
 {\mathrm{WantsOther}(h,k,x)}\\[.5em]
\inferrule{\color{added}\text{同じ神の認識の比較を作用の比較へ}}
 {\mathrm{KnowsAt}(h,g,a)\quad\mathrm{KnowsAt}(h,g,b)\quad a<b}
 {\iota_{h,k,x}(a)<\iota_{h,k,x}(b)}\\[.5em]
\inferrule{\text{第三部命題37と}\color{added}\text{同じ作用の比較を欲望の比較へ}}
 {\iota_{h,k,x}(a)<\iota_{h,k,x}(b)}
 {d_{h,k,x}(\iota_{h,k,x}(a))<d_{h,k,x}(\iota_{h,k,x}(b))}
\end{gathered}''','ThroughIVAgency.IV37','Ethica/Closed/RationalConcern.lean')

edit('IV','命題37の別証明','IV.37a',
r'''\begin{aligned}
\Gamma_{37a}(h,k,t)\to\exists g\,\bigl[&\mathrm{God}(g)\land \mathrm{JointAccess}(h,k,g)
\land \mathrm{WantsEnjoyment}(h,k,g,t)\\[-.2em]
&{}\land\exists d\,(\mathrm{ThatDesire}(h,k,g,t,d)\land
 \forall a,b\,(a<b\to R_{h,t,d}(a)<R_{h,t,d}(b)))\bigr].
\end{aligned}''',
r'命題36が与える共同の最高善の対象を固定する。第三部命題31とその系から、相手も同じ善を愛するときの新しい支えと、同じ愛への一致を求める働きを得る。共同で享受できることと、相手の享受を欲することは別であり、後者には補完が要る。最後に、比較する享受の度合い $a,b$ をその作用と努力の順序に移し、第三部命題37によって \emph{この相手を対象とする同じ欲望} $d$ の強さ $R_{h,t,d}$ を比較する。時点の前後、別々の欲望の比較、誰もが実際に享受することは結論しない。',
r'''\begin{gathered}
\inferrule{\text{本部命題36・第三部命題31とその系}}
 {\Gamma_{37a}(h,k,t)}
 {\mathrm{EqualEligibility}(h,k,g)\quad \mathrm{FreshSupport}(h,k,g)
       \quad \mathrm{AimToAgree}(h,k,g,t)}\\[.55em]
\inferrule{\color{added}\hyperlink{SB-IV-37aa}{\text{相手の享受への接続}}}
 {\mathrm{EqualEligibility}(h,k,g)\quad \mathrm{FreshSupport}(h,k,g)
       \quad \mathrm{AimToAgree}(h,k,g,t)}
 {\mathrm{WantsEnjoyment}(h,k,g,t)}\\[.55em]
\inferrule{\text{第三部命題37と}\ \color{added}\hyperlink{SB-IV-37ar}{\text{同じ欲望の尺度への接続}}}
 {\mathrm{ThatDesire}(h,k,g,t,d)\quad a<b\quad
   \color{added}\text{\hyperlink{SB-IV-37ad}{欲望の特定}・
    \hyperlink{SB-IV-37ai}{作用}・\hyperlink{SB-IV-37ae}{努力}}}
 {R_{h,t,d}(a)<R_{h,t,d}(b)}
\end{gathered}''','ThroughIIIEmbodied.IV37AliterRanked','Ethica/Closed/SharedGoodConcern.lean')

edit('IV','命題38','IV.38',
r'''\begin{gathered}
\Gamma_{38}(h,g,x,\ell,u)\to \exists b,o\,[\mathrm{Direct}(h,b)\land\mathrm{PerceivesOperation}(h,b,o)\\
{}\land(\mathrm{Change}(b,x,\ell,u)\to\mathrm{Good}(h,x)\land\mathrm{Fosters}(h,x))\\
{}\land(\mathrm{Change}(b,x,u,\ell)\to\mathrm{Bad}(h,x)\land\mathrm{Impedes}(h,x))].
\end{gathered}''',
'変状を受けられる仕方と働きかけられる仕方を別に比較する。それぞれの仕方を失わず、少なくともどちらかに新しい仕方が一つあることを拡大とした。第二部命題14はその仕方の知覚を与える。知覚の増加が理解に役立つという判定には補完が要る。縮小の場合は、知覚の命題を逆に読むのではなく、同じ比較で失われる働きが害に当たるという補完から命題27を用いる。拡大と縮小はこの式で別々の条件としており、有用さの程度の単調増加や減少を判定する尺度は与えていない。 多くの変状を知覚できても、多くを十全に理解できるとは限らない。知覚の幅と理解への寄与を同じ尺度に移す条件が必要であり、受容能力が下がる場合を示すには、第二部命題14を逆に使える条件も別に確認する。 共通モデルで同じ身体の異なる二つの作用を同じ観念8が表す。作用を二つ区別しても、別々の観念が二つあるとは限らない。',
r'''\begin{gathered}
\inferrule{\text{第二部命題14と能力を同じ身体へ移す補完}}
 {\text{同じ身体で、どちらかの働きが新たに可能}}
 {\mathrm{PerceivesOperation}(h,b,o)}\\[.5em]
\inferrule{\text{命題26と評価への二つの補完}}
 {\mathrm{PerceivesOperation}(h,b,o)\quad\mathrm{Change}(b,x,\ell,u)}
 {\mathrm{Good}(h,x)\land\mathrm{Fosters}(h,x)}\\[.5em]
\inferrule{\text{命題27と}\color{added}\text{知覚できる働きの縮小が害になる}}
 {\mathrm{PerceivesOperation}(h,b,o)\quad\mathrm{Change}(b,x,u,\ell)}
 {\mathrm{Bad}(h,x)\land\mathrm{Impedes}(h,x)}
\end{gathered}''','ThroughIVAgency.IV38','Ethica/Closed/BodilyAptitude.lean')

edit('IV','命題39','IV.39',
r'''\Gamma_{39}(h,g,x,y,s,u,v)\to \mathrm{Good}(h,x)\land\mathrm{Bad}(h,y).''',
'人体の形相を、部分間の結びつきと運動伝達の比を保つ組織として扱う。部分の個体が全部同じだとはしない。形相を保つ処置が比較基準より能力を保たせることと、比が変わって以前の個体が失われ、働きの幅が狭くなることは別の補完を要する。それぞれで知覚と能力の比較に関する命題38を適用する。構造が保たれるだけで任意の基準より能力が増えるという一般則ではない。 身体の形が保たれることだけでは、外物に働きかける能力の幅が増すとは限らない。原文が述べる同じ身体の能力の保存と、別の身体と比較した能力の大小を分ける。後半でも、単なる数値の比の変化と個体の形の喪失を区別する。 共通モデルでは、身体4の構成部分108の、さらに内側の構成員を取り替えた例で形の保存を確認した。人体全体に同じ変化が起きた、あるいはそれだけで善と判定できるという意味ではない。',
r'''\begin{gathered}
\inferrule{\color{added}\text{形相を保つ処置と能力の比較}}
 {\mathrm{SameUnion}(b,s,u)}{\mathrm{Broadens}(b,s,u)}\\[.5em]
\inferrule{\text{命題38}}
 {\mathrm{Broadens}(b,s,u)\quad\mathrm{Change}(b,x,s,u)}{\mathrm{Good}(h,x)}\\[.5em]
\inferrule{\color{added}\text{比の変更と以前の個体の終わり}}
 {\neg\mathrm{SameRatio}(b,s,v)\quad\mathrm{Change}(b,y,s,v)}
 {\mathrm{FormerIndividualEnds}(b,s,v)}\\[.5em]
\inferrule{\color{added}\text{以前の個体の終わりと働きの喪失}}
 {\mathrm{FormerIndividualEnds}(b,s,v)\quad\mathrm{Change}(b,y,s,v)}
 {\mathrm{Broadens}(b,v,s)}\\[.5em]
\inferrule{\text{命題38}}
 {\mathrm{Broadens}(b,v,s)\quad\mathrm{Change}(b,y,s,v)}{\mathrm{Bad}(h,y)}
\end{gathered}''','ThroughIVAgency.IV39','Ethica/Closed/OrganizationalContinuity.lean')

edit('IV','命題39の備考（訳）','IV.39s',
r'''\begin{gathered}
\Gamma_{39s}(b,x,s,t)\land\mathrm{SignsContinue}(b,s,t)\to\\
\mathrm{FormerIndividualEnds}(b,s,t)\land\mathrm{SignsContinue}(b,s,t).
\end{gathered}''',
'「死」を以前の形相をもつ個体が終わることとして読む条件を示す。血の循環などの徴候は独立に存続しうるものとして仮定し、組織の比が変わったことからそれらの停止を導かない。詩人の逸話が事実だという主張や、両条件を満たす身体が必ず存在するという主張ではない。',
r'''\begin{gathered}
\inferrule{\color{added}\text{比の変更と以前の個体の終わり}}
 {\neg\mathrm{SameRatio}(b,s,t)\quad\mathrm{Change}(b,x,s,t)}
 {\mathrm{FormerIndividualEnds}(b,s,t)}\\[.5em]
\inferrule{\text{連言導入}}
 {\mathrm{FormerIndividualEnds}(b,s,t)\quad\mathrm{SignsContinue}(b,s,t)}
 {\mathrm{FormerIndividualEnds}(b,s,t)\land\mathrm{SignsContinue}(b,s,t)}
\end{gathered}''','ThroughIVAgency.IV39s','Ethica/Closed/OrganizationalContinuity.lean')

edit('IV','命題40','IV.40',
r'''\begin{gathered}
\Gamma_{40}(c,h,g,x)\to
[\mathrm{Concord}(c,x)\to\mathrm{Good}(h,x)\land\mathrm{Fosters}(h,x)]\\
{}\land[\mathrm{Discord}(c,x)\to\mathrm{Bad}(h,x)\land\mathrm{Impedes}(h,x)].
\end{gathered}''',
'社交上の協調それ自体から理性を結論せず、その協調が当の構成員の理性的努力を可能にする場合を取り出す。命題26でその同じ努力が理解に関わることを示し、当のものの善さへの補完を置いて、命題27で理解への寄与を確かめる。不和も共同体という名前だけで悪とせず、当人にとってのある善が妨げられることを当人が確かに知るという条件を使う。命題35の逆は使わない。 行動が協調していることだけでは、その協調が理性から生じるとはいえない。同じ習慣から協調する場合もある。第四部命題35を根拠にして有用性を導くには、ここでの協調が理性による同じ働きであることを確認する必要がある。 共通モデルでは、外的な手段120が実際の過程に関与しても、その手段自体を理性的に有用と判定する条件を満たさない。共同体の成員関係や協調の評判だけで、その条件を代用しない。',
r'''\begin{gathered}
\inferrule{\color{added}\text{当人の理性的努力を支える協調}}
 {\mathrm{Concord}(c,x)\quad\mathrm{Member}(h,c)}{\text{当人の同じ理性的努力}}\\[.5em]
\inferrule{\text{命題26・27と}\color{added}\text{当の努力を可能にするものの善さ}}
 {\text{当人の同じ理性的努力}}
 {\mathrm{Good}(h,x)\land\mathrm{Fosters}(h,x)}\\[.5em]
\inferrule{\text{命題27と}\color{added}\text{特定の善を妨げる不和}}
 {\mathrm{Discord}(c,x)\quad\mathrm{Member}(h,c)}
 {\mathrm{Bad}(h,x)\land\mathrm{Impedes}(h,x)}
\end{gathered}''','ThroughIVAgency.IV40','Ethica/Closed/CivicUsefulness.lean')

edit('IV','命題41','IV.41',
r'''\begin{gathered}
\Gamma_{41}(h,g,b,e,\ell,u,i,j)\to
[\mathrm{Joy}(e,b)\to\mathrm{Good}(h,e)]\\
{}\land[\mathrm{Sadness}(e,b)\to\mathrm{Bad}(h,e)].
\end{gathered}''',
'同じ人体の変状とそれに対応する観念を固定する。第三部命題11で身体の活動を助けたり妨げたりする同じ作用を精神について追い、さらにその変化が当の身体で知覚できる働きの範囲を広げたり縮めたりすることを補完する。そのうえで命題38を使う。範囲の拡大・縮小の条件が外れる場合や、悲しみが別の有害な感情を抑える間接的な場合は、この判定の射程外である。 当の活動力の増加と、変状を受けたり他物を変状させたりできる仕方が増すことは別である。第四部命題38の証明経路を使うには、喜びと悲しみのそれぞれについて、直接的な力の変化が当の能力の幅に結びつくことを示す必要がある。 共通モデルで、同じ身体の別の作用に喜びと悲しみが対応し、善と害の判定も特定できる。ただしその作用を表す観念の対象8は、身体4の存在を生じさせる原因ではない。',
r'''\begin{gathered}
\inferrule{\text{第三部命題11と}\color{added}\text{喜びと活動の助長}}
 {\mathrm{Joy}(e,b)\quad\text{当の変状に対応する観念 }i}
 {\mathrm{SupportsThinking}(i,h)}\\[.5em]
\inferrule{\text{命題38と}\color{added}\text{喜びによる同じ身体の範囲の拡大}}
 {\mathrm{Joy}(e,b)\quad\mathrm{SupportsThinking}(i,h)}
 {\mathrm{Good}(h,e)}\\[.5em]
\inferrule{\text{第三部命題11と}\color{added}\text{悲しみと活動の阻害}}
 {\mathrm{Sadness}(e,b)\quad\text{当の変状に対応する観念 }i}
 {\mathrm{RestrictsThinking}(i,h)}\\[.5em]
\inferrule{\text{命題38と}\color{added}\text{悲しみによる同じ身体の範囲の縮小}}
 {\mathrm{Sadness}(e,b)\quad\mathrm{RestrictsThinking}(i,h)}
 {\mathrm{Bad}(h,e)}
\end{gathered}''','ThroughIIIEmbodied.IV41','Ethica/Closed/DirectValence.lean')

edit('IV','命題42','IV.42',
r'''\begin{gathered}
\Gamma_{42}(h,g,b,e,\ell,u,i,j)\to
[\mathrm{Cheerfulness}(e,b)\to \mathrm{Good}(h,e)\land\neg\mathrm{Broadens}(b,u,\ell)]\\
{}\land[\mathrm{Melancholy}(e,b)\to\mathrm{Bad}(h,e)].
\end{gathered}''',
'快活さは身体全体の喜びとして、命題39の形相保存の経路を用いる。部分が一様に変状したことだけから身体の組織の保存は従わず、その接続を補完する。この身体の二つの状態の比較が拡大なら、同じ比較は同時に縮小ではない。「過剰でない」はここではこの範囲の縮小がないことに限る。憂鬱は同じ身体の悲しみとして、命題41の直接の害の経路を用いる。 各部分が一様に強まることを同量の増加と読むと、部分の比は保たれない。原文を比例的な変化の意味で読むならこの例には当たらないが、過剰がないという別の評価には、比の保存と全身の能力の関係が必要になる。 共通モデルで知覚される二つの作用を使い、一つを残してもう一つを加える範囲の比較を行った。同じ二つの範囲で逆向きにも厳密に広がるわけではない。この比較は生理的状態の変化や全身的な快活さの実例ではない。',
r'''\begin{gathered}
\inferrule{\color{added}\text{全身の快活さが形相を保つ}}{\mathrm{Cheerfulness}(e,b)}
 {\mathrm{SameUnion}(b,\ell,u)\quad\mathrm{Change}(b,e,\ell,u)}\\[.5em]
\inferrule{\text{命題39の保存経路と厳密包含の非対称性}}
 {\mathrm{SameUnion}(b,\ell,u)\quad\mathrm{Change}(b,e,\ell,u)}
 {\mathrm{Good}(h,e)\land\neg\mathrm{Broadens}(b,u,\ell)}\\[.5em]
\inferrule{\text{命題41と}\color{added}\text{憂鬱は身体全体の悲しみ}}
 {\mathrm{Melancholy}(e,b)}{\mathrm{Bad}(h,e)}
\end{gathered}''','ThroughIIIEmbodied.IV42','Ethica/Closed/WholeBodyValence.lean')

edit('IV','命題43','IV.43',
r'''\begin{gathered}
\Gamma_{43+}(w,h,e,g,b,c,\ell,u,o)\to
  \mathrm{Persists}(w,h,e)\land\mathrm{Bad}(h,e),\\
\Gamma_{43-}(w,h,e,g)\to \exists z\,[\mathrm{Pain}(w,h,z)\land
  \mathrm{RetainsCapacity}(w,h,z,e)\\
{}\land\mathrm{IndirectlyUseful}(w,h,z,e)].
\end{gathered}''',
'過剰になりうる快さの具体例を指定し、その同じ外因が強く作用して快さが長く残り、他の働きの範囲が狭まる場合に命題38で害とする。第二の経路では、同じ過剰な快さが実際に抑えられたとき、命題7で取り出す対抗感情がその痛みであると同定する。身体の働きを保ったことと、その点で痛みが役に立つことは別の補完である。痛みが直接には悪いという命題41の結論を覆さず、適切な痛みがいつでも存在することも示さない。 より強い情動があり、反対の痛みもありうるとしても、当の快に対しより強く反対する痛みが存在することは従わない。また強い局所の快が身体の他の働きを妨げるかどうかは、強さの比較だけからは出ない。 共通モデルでは悲しみの記録と、別の受動の強さを比較する経路を区別した。反対の作用がその受動に届く場合にだけ抑止が生じる比較であり、悲しみそのものを有用な痛みと同定しない。',
r'''\begin{gathered}
\inferrule{\text{命題5と命題6の持続条件}}
 {\text{当の快さの外因が当人の力を上回る}}
 {\mathrm{Persists}(w,h,e)}\\[.5em]
\inferrule{\text{命題38と}\color{added}\text{残る局部の快さが他の働きを妨げる}}
 {\text{過剰な局部の快さの持続}}{\mathrm{Bad}(h,e)}\\[.5em]
\inferrule{\text{命題7と対抗感情の同定}}
 {\text{当の過剰な快さが抑えられた}}
 {\text{その快さに対抗する同じ痛み}}\\[.5em]
\inferrule{\color{added}\text{当の抑止が働きの保持に結びつく}}
 {\text{その快さを抑える同じ痛み}}{\mathrm{RetainsCapacity}(w,h,z,e)}\\[.5em]
\inferrule{\color{added}\text{働きの保持による間接的な有用性}}
 {\mathrm{RetainsCapacity}(w,h,z,e)}{\mathrm{IndirectlyUseful}(w,h,z,e)}
\end{gathered}''','ThroughIVAgency.IV43Excess / IV43Pain','Ethica/Closed/LocalPleasure.lean')

edit('IV','命題44','IV.44',
r'''\Gamma_{44}(w,h,e,g,b,c,\ell,u,v,o,i)\to
 [\mathrm{ExcessiveLove}(w,h,e,c)\land\mathrm{HindersOtherDesires}(w,h,v)].''',
'命題43で害になるとした同じ局部の快さについて、同じ外因の観念が伴う喜びだと認める条件を置く。そこで感情定義6と同じ構成を使い、この愛が過剰だと判定する。欲望の経路では、同じ過剰な感情から生じた欲望と、別の感情から生じた競合する欲望を特定する。第三部命題37の比較を使うが、欲望の強さが他より大きいことと、それが他の欲望を妨げることは別である。適用できる事例を示す条件付きの式であり、すべての愛や欲望が過剰だとは言わない。 強い感情から出る欲望が、同じ由来のより弱い場合より強いとしても、別の由来を持つ競合する欲望より強いとは限らない。愛の経路と、欲望の間で順位を移す経路を分けて扱う。 共通モデルでは対象120に喜びと欲望が向くが、第2の欲望の対象がないので、競合する欲望を抑えるという比較には使えない。',
r'''\begin{gathered}
\inferrule{\text{命題43・感情定義6と}\color{added}\text{同じ外因を伴う喜び}}
 {\text{当の局部の快さの害}\quad\text{当の外因を示す観念}}{\mathrm{ExcessiveLove}(w,h,e,c)}\\[.5em]
\inferrule{\color{added}\text{競合する欲望とその由来の同定}}
 {\text{当の快さが残り、害になる}}
 {\text{競合する欲望とその由来であるより弱い感情}}\\[.5em]
\inferrule{\text{第三部命題37と同じ由来における比較の補完}}
 {\text{二つの感情の強さを比較}}
 {\text{それぞれから生じた欲望の強さを比較}}\\[.5em]
\inferrule{\color{added}\text{欲望の強さから競合する欲望の阻害へ}}
 {\text{同じ過剰な感情から来た欲望のほうが強い}}
 {\mathrm{HindersOtherDesires}(w,h,v)}
\end{gathered}''','ThroughIVAgency.IV44','Ethica/Closed/ExcessiveLoveDesire.lean')

edit('IV','命題45','IV.45',
r'''\begin{gathered}
\Gamma_{45}(h,g,b,k,x,z,o,o_z,t)\to
 [(\exists e\,\mathrm{IntendsObstruction}(h,k,e,t)\land\mathrm{Bad}(k,e))\\
 {}\land\neg\mathrm{GoodAsHatred}(h,k,t)].
\end{gathered}''',
'備考に従い、憎しみの対象を人間に限る。第三部命題28の同じ対象を取り除こうとする経路を用い、第三部命題39でいう作用の方向を追う。相手にとって悪いものを意図することと、その憎しみ自体が善でないことは別の補完を要し、相手に実際に害が起きたとは言わない。第三部命題39の抑制の比較や、本部命題37の他者にも善を望む経路を再現した式ではない。 同じ人への憎しみがありながら、より大きな害を恐れて現に阻害へ向かわない場合がある。原文の命題39の引用を絶対化せず、害する傾向とその作用を分ける。別経路として、憎しみに伴う当の悲しみが直接には善くないことは第四部命題41から言えるが、現在の傾向を含む原証とは別である。 共通モデルでは対象108に悲しみが帰属し、その対象の妨げを確かめられるが、108は人間ではない。人への憎しみの実例や、相手に害を及ぼす意図とは区別する。',
r'''\begin{gathered}
\inferrule{\text{第三部命題28}}
 {\text{同じ相手への憎しみと、相手がいなくなる像}}
 {\mathrm{AimsToRemove}(h,k,t)}\\[.5em]
\inferrule{\color{added}\text{同じ相手に対する妨害の意図}}
 {\mathrm{AimsToRemove}(h,k,t)\quad\mathrm{Human}(k)}
 {\mathrm{IntendsObstruction}(h,k,e,t)}\\[.5em]
\inferrule{\color{added}\text{妨害の内容を相手の悪さとして判定}}
 {\mathrm{IntendsObstruction}(h,k,e,t)}{\mathrm{Bad}(k,e)}\\[.5em]
\inferrule{\color{added}\text{妨害を目指す憎しみ自体は善でない}}
 {\mathrm{IntendsObstruction}(h,k,e,t)\quad\mathrm{Bad}(k,e)}
 {\neg\mathrm{GoodAsHatred}(h,k,t)}
\end{gathered}''','ThroughIIIEmbodied.IV45','Ethica/Closed/HostileAim.lean')

edit('IV','命題45の系1','IV.45c1',
r'''\Gamma_{45c1}(h,k,a,t)\to\neg\mathrm{GoodAsHostileAffect}(h,a,t).''',
'関連感情が同じ相手への憎しみに由来する場合に、命題45の妨害の意図と評価の枝を使う。妬みや嘲りなどの名称だけを理由に評価を移さず、当の妨害の意図を共有する面だけを扱う。',
r'''\inferrule{\text{命題45の意図の経路と}\color{added}\text{同じ妨害の意図における評価の移送}}
 {\text{同じ相手への妨害を目指す憎しみと関連感情}}
 {\neg\mathrm{GoodAsHostileAffect}(h,a,t)}''','ThroughIIIEmbodied.IV45c1','Ethica/Closed/HostileAim.lean')

edit('IV','命題45の系2','IV.45c2',
r'''\begin{gathered}
\Gamma_{45c2}(h,k,a,t)\to [\mathrm{Dishonorable}(h,a)\\
{}\land\forall c\,(\mathrm{CivicMember}(c,h)\land\mathrm{Prohibited}(c,a)\to\mathrm{Unjust}(c,h,a))].
\end{gathered}''',
'憎しみから生じた欲望そのものが当の妨害を目指すことを補完して、恥ずべきとの評価を得る。不正の判定には、その人が市民として属する共同体がそれを禁じる規準を別途指定する。自然状態にも同じ意味での不正を帰するのではない。',
r'''\begin{gathered}
\inferrule{\text{命題45の意図の経路と}\color{added}\text{当の欲望と同じ妨害の対応}}
 {\text{同じ相手への妨害を目指す憎しみと、そこから来る欲望 }a}
 {\mathrm{IntendsObstruction}(h,k,a,t)}\\[.5em]
\inferrule{\color{added}\text{悪い妨害を欲することは恥ずべき}}
 {\mathrm{IntendsObstruction}(h,k,a,t)\quad\mathrm{Bad}(k,a)}
 {\mathrm{Dishonorable}(h,a)}\\[.5em]
\inferrule{\color{added}\text{同じ欲望への市民状態の規準}}
 {\mathrm{CivicMember}(c,h)\quad\mathrm{Prohibited}(c,a)\quad\mathrm{IntendsObstruction}(h,k,a,t)}
 {\mathrm{Unjust}(c,h,a)}
\end{gathered}''','ThroughIIIEmbodied.IV45c2','Ethica/Closed/HostileAim.lean')

edit('IV','命題46','IV.46',
r'''\begin{gathered}
\Gamma_{46}(h,k,a,t)\to[\mathrm{AvoidReciprocalHatred}(h,k,t)\land
 \mathrm{StrivesForGenerosity}(h,k,t)],\\
\Gamma_{46r}(h,k,a,b,t,u)\to\\[-.2em]
[\mathrm{EndsInfluence}(k,h,a,t)
 \land\neg\mathrm{SadnessToward}(k,h,u)\land\mathrm{JoyToward}(k,h,u)].
\end{gathered}''',
'命題45の系1は、相手の感情が憎しみに由来する面で善いとは言えないことを示す。この判断を、理性に導かれる人が報復を避けようとすることに移す補完と、寛仁という応答が可能ならそれを試みるという補完を区別する。ここでは本部命題19・37から直接その努力を出したわけではない。別の結果として、同じ衝突で反対の働きが十分に強く、さらに同じ相手に帰される喜びが後で生じる場合だけ、第三部命題43・44による変化を示す。寛仁を試みるだけで成功するとはしない。 共通モデルでは一人の喜びと悲しみが同じ対象に向き、対抗する作用が受動を抑えない場合もある。相手への寛仁や相手の憎しみの消滅を示す事例ではない。',
r'''\begin{gathered}
\inferrule{\text{命題45の系1と}\color{added}\text{理性的に報復を避ける}}
 {\text{当の敵意を識別した理性的な応答}}
 {\mathrm{AvoidReciprocalHatred}(h,k,t)}\\[.5em]
\inferrule{\color{added}\text{可能な寛仁を試みる}}
 {\mathrm{AvoidReciprocalHatred}(h,k,t)\quad\text{寛仁が可能}}
 {\mathrm{StrivesForGenerosity}(h,k,t)}\\[.5em]
\inferrule{\text{第三部命題43}}
 {\text{同じ衝突で反対の働きが十分に強い}}
 {\mathrm{EndsInfluence}(k,h,a,t)}\\[.5em]
\inferrule{\text{第三部命題44と}\color{added}\text{後の悲しみが同じ面で止む条件}}
 {\mathrm{EndsInfluence}(k,h,a,t)\quad\text{同じ相手に帰される後の喜び}}
 {\neg\mathrm{SadnessToward}(k,h,u)\land\mathrm{JoyToward}(k,h,u)}
\end{gathered}''','ThroughIIIEmbodied.IV46 / IV46Relief','Ethica/Closed/GenerousReply.lean')

edit('IV','命題47','IV.47',
r'''\begin{gathered}
\Gamma_{47}(h,g,x,p,t)\to
[\mathrm{Fear}(h,x,p,t)\to\mathrm{Bad}(h,x)\land\neg\mathrm{PureGood}(h,x)]\\
{}\land[\mathrm{Hope}(h,x,p,t)\to\neg\mathrm{PureGood}(h,x)
 \land\exists y\,(\mathrm{Fear}(h,y,p,t)\land\mathrm{Bad}(h,y))],\\
\Gamma_{47r}(w,h,e,g,p,t)\to \exists z\,[
 \mathrm{Fear}(h,z,p,t)\land\mathrm{IndirectlyUseful}(w,h,z,e)].
\end{gathered}''',
'当の恐れが同じ身体変状の悲しみであることを指定し、命題41から直接の害を得る。希望に伴う恐れは同じ不確実な出来事に関わるが、希望の喜びと同一のものではない。それに害のある側面が伴うことから、希望それ自体が善だとは判定しない。希望全体を悪いとする式ではない。間接的な益は、実際に過剰な快さを抑えた対抗感情が恐れにも当たる場合に限り、命題43を用いて別に示す。 恐れの悲しみが直接には善くないことと、恐れを伴う希望の喜びの成分まで直接に善くないことは別である。命題47が評価するのは、不確かな対象への希望・恐れの組み合わせであり、喜びだけを取り出した命題41の読みと区別する。 共通モデルで同じ未来の像に結果の疑いがある読みとない読みが成り立つ。また同時点の悲しみ52はその像の対象120に帰属しない。希望と恐れを同じ不確かな出来事に結びつけるには別の根拠が要る。',
r'''\begin{gathered}
\inferrule{\text{命題41と}\color{added}\text{同じ恐れの身体における悲しみ}}
 {\mathrm{Fear}(h,y,p,t)}{\mathrm{Bad}(h,y)}\\[.5em]
\inferrule{\color{added}\text{恐れは直接の害を含むので純粋に善くない}}
 {\mathrm{Fear}(h,y,p,t)\quad\mathrm{Bad}(h,y)}
 {\neg\mathrm{PureGood}(h,y)}\\[.5em]
\inferrule{\color{added}\text{同じ不確実事態の恐れは希望にも伴う}}
 {\mathrm{Hope}(h,x,p,t)\quad\mathrm{Fear}(h,y,p,t)\quad\mathrm{Bad}(h,y)}
 {\neg\mathrm{PureGood}(h,x)}\\[.5em]
\inferrule{\text{命題43と対抗感情の同定}}
 {\text{過剰な快さを抑える対抗感情が当の恐れ}}
 {\exists z\,[\mathrm{Fear}(h,z,p,t)\land\mathrm{IndirectlyUseful}(w,h,z,e)]}
\end{gathered}''','ThroughIIIEmbodied.IV47 / ThroughIVAgency.IV47Indirect','Ethica/Closed/MixedUncertainty.lean')

edit('IV','命題48','IV.48',
r'''\begin{gathered}
\Gamma_{48}(h,k,g,e,i)\land[\mathrm{Overesteem}(h,k,e)\lor\mathrm{Underesteem}(h,k,e)]\\
{}\to\neg K_2(h,i)\land\mathrm{Bad}(h,e)\land\mathrm{Impedes}(h,e).
\end{gathered}''',
'過大評価と過小評価を同じ内容として扱わず、同じ対象について正しい度合いから外れた観念をそれぞれ指定する。第二部命題41と第一部公理6から、そのような観念が第二種の認識ではないことを示す。それだけで悪いとは言えない。当の評価が知られた善を妨げるという別の補完を置き、命題27から理解への障害を得る。 実際より高く、または低く評価することは、正しい判断とは両立しない。ただし合理的でない判断が当の機会の理解を妨げることまでは、誤った評価という定義だけから出ない。「正しくない」と「理解の働きを妨げる」を結ぶ条件が要る。 共通モデルでは、内容120についての過大評価の事例と、十全な観念に基づく理解が両立する。この過大評価が当の理解を妨げたことまでは確認できない。',
r'''\begin{gathered}
\inferrule{\text{第一部公理6と}\color{added}\text{同じ対象における評価の不一致}}
 {\text{当の対象への過大評価または過小評価}}{\neg\mathrm{True}(i)}\\[.5em]
\inferrule{\text{第二部命題41の対偶}}
 {\neg\mathrm{True}(i)}{\neg K_2(h,i)}\\[.5em]
\inferrule{\text{命題27と}\color{added}\text{同じ誤った評価が既知の善を妨げる}}
 {\text{当の対象について真でない評価}}{\mathrm{Bad}(h,e)\land\mathrm{Impedes}(h,e)}
\end{gathered}''','ThroughIVAgency.IV48','Ethica/Closed/BiasedEsteem.lean')


edit('IV','命題49','IV.49',
r""" \begin{gathered}
\Gamma_{49}(h,g,b,k,u,x,t)\to[
 \mathrm{Joy}(h,x,t)\land\mathrm{AcceptsPraise}(h,k,u,t)\\
{}\land\mathrm{OverestimatesSelf}(h,u,t)].
\end{gathered}""",
r'他人 $k$ が自分について褒めた内容 $u$ と、それを見て生じる喜び $x$ は別である。第三部命題25の肯定の経路だけを使い、喜びから当の内容を肯定しようとする努力を得る。そこから称賛を受け入れることと、自愛のもとでその評価を自分に当てはめることは、それぞれ補完条件を要する。共通モデルでは過大な評定を独立に置いたうえで、同じ性質について受容と過大評価を確認した。当の性質とは別の性質に判定は移らない。称賛に喜ぶこと自体は過大評価の証拠ではなく、原文の「容易に」を確率や例外のない結果としては表さない。',
r"""\begin{gathered}
\inferrule{\color{added}\text{\hyperlink{SB-IV-49a}{SB-IV-49a}}}
 {\text{相手 }k\text{ が自分について内容 }u\text{ を過大に称賛したと見る}}
 {\mathrm{Joy}(h,x,t)}\\[.5em]
\inferrule{\text{第三部命題25の肯定の経路}}
 {\text{内容 }u\text{ の現前}\quad \mathrm{Joy}(h,x,t)\quad
  \text{同じ作用での結び付き}}
 {\mathrm{AffirmsOf}(h,h,u,t)}\\[.5em]
\inferrule{\color{added}\text{\hyperlink{SB-IV-49b}{SB-IV-49b}}}
 {\mathrm{AffirmsOf}(h,h,u,t)\quad\text{同じ称賛}}
 {\mathrm{AcceptsPraise}(h,k,u,t)}\\[.5em]
\inferrule{\color{added}\text{\hyperlink{SB-IV-49c}{SB-IV-49c}}}
 {\mathrm{AcceptsPraise}(h,k,u,t)\quad\text{自愛と同じ過大な称賛}}
 {\mathrm{OverestimatesSelf}(h,u,t)}
\end{gathered}""",'ThroughIIIEmbodied.IV49Presented','Ethica/Closed/BiasedEsteem.lean')

edit('IV','命題50','IV.50',
r'''\begin{gathered}
\Gamma_{50}(h,k,g,e,x,q,o)\to[
 \mathrm{Bad}(h,e)\land\mathrm{SufficientRationalAidMotive}(h,k,x)].
\end{gathered}''',
'同情が当の身体の悲しみである限り、命題41から直接の害を示す。相手の苦境を和らげる同じ善は、命題37によって相手にも欲する。これを理性的な援助の動機として十分とする条件を置く。同情が援助を動機づける場合や、援助の価値を否定するのではない。ここで示すのは、同じ援助を志すために同情が必要ではないという条件付きの結論であり、援助の成功ではない。第三部命題27の系3による同情からの援助の枝は、原文の引用として残す。 同情の悲しみは直接には善くなく、同じ救助を理性だけで望むこともできる。ただし、別の動機でも同じ救助が可能だからといって、同情が実際の機会で補助的な効用まで持たないとは限らない。備考自身が区別する理性を持たない場合までは主張しない。 共通モデルで同じ贈与106は好意に動機づけられ、理性にも導かれるが、その後の悲しみ52とは別である。これを同情に動機づけられた救助とは呼ばない。',
r'''\begin{gathered}
\inferrule{\text{命題41と}\color{added}\text{同情は同じ身体の悲しみ}}
 {\text{相手への同情 }e}{\mathrm{Bad}(h,e)}\\[.5em]
\inferrule{\text{命題37}}
 {\text{同じ善 }x\text{ を自らにも欲する理性的努力}}{\mathrm{WantsOther}(h,k,x)}\\[.5em]
\inferrule{\color{added}\text{同じ援助に理性的な動機が足りる}}
 {\mathrm{WantsOther}(h,k,x)\quad\text{その善は相手の苦境を和らげる}}
 {\mathrm{SufficientRationalAidMotive}(h,k,x)}
\end{gathered}''','ThroughIIIEmbodied.IV50','Ethica/Closed/AidWithoutPity.lean')

edit('IV','命題50の系','IV.50c',
r'''\Gamma_{50c}(h,k,g,e,x,q,o)\to\mathrm{StrivesNotMovedByPity}(h,k,e).''',
'命題50の直接の害と理性的な援助の動機をともに用いる。相手への援助をやめるという意味ではなく、その援助について、悲しみとしての同情に動かされずにすむよう努めるという判定である。同情が実際に消えることや、理性に基づく援助がどの場面でも可能であることは結論しない。',
r'''\inferrule{\text{命題50と}\color{added}\text{援助の動機を保って同情を避ける}}
 {\mathrm{Bad}(h,e)\quad\mathrm{SufficientRationalAidMotive}(h,k,x)
  \quad\text{当の理性的努力}}
 {\mathrm{StrivesNotMovedByPity}(h,k,e)}''','ThroughIIIEmbodied.IV50c','Ethica/Closed/AidWithoutPity.lean')

edit('IV','命題51','IV.51',
r'''\Gamma_{51}(h,k,r,x,e,t,i)\to[
 \mathrm{Favor}(h,k,r,x,e,t)\land\mathrm{Acts}(h,e)\land\mathrm{True}(i)].''',
'援助者、受け手、好意を持つ人の三つの役を区別する。好意の定義19に合わせ、別の人を助けた者に帰される喜びを扱う。その喜びを生んだ同じ観念が第二種の認識であれば、第二部命題41で真を得て、第三部命題1で当の作用を能動とする。能動が喜びや欲望に限られるという第三部命題59の逆を使って、喜び一般が能動だとしたのではない。 能動に属する感情が喜びか欲望であることから、恩恵を見た人の好意に能動の事例があるとは直接には出ない。別証でも、援助者、受け手、観察者を分け、観察者自身の援助の努力が当の観察で助けられたという条件を用いる。 共通モデルで、好意に応じる喜び51は実際に表れる。しかしその喜びは、このモデルで観念から生じると確認できた作用のどれでもない。喜びであることから能動だとはいえない。',
r'''\begin{gathered}
\inferrule{\text{感情定義19と好意の定義}}
 {\text{ある人が別の人を援助した}\quad\text{喜びはその援助者に帰される}}
 {\mathrm{Favor}(h,k,r,x,e,t)}\\[.5em]
\inferrule{\text{第二部命題41と第三部命題1}}
 {\text{当の作用を生んだ観念 }i\text{ は第二種の認識}}
 {\mathrm{Acts}(h,e)\land\mathrm{True}(i)}
\end{gathered}''','ThroughIIIEmbodied.IV51','Ethica/Closed/ActiveFavor.lean')

edit('IV','命題51の別証明','IV.51a',
r'''\begin{gathered}
\Gamma_{51a}(h,k,r,x,q,g,t,o)\to \exists e\,
 [\mathrm{Favor}(h,k,r,x,e,t)\\{}\land\mathrm{Sustains}(h,k,x,q,t)].
\end{gathered}''',
'命題37により、受け手にとっても同じ善を欲する場合を先に確定する。別の援助者がその同じ善を実際にもたらしたと知覚し、そのことが好意を持つ人の努力を助けるとする。そこから同じ援助者に帰される喜びを得るまでは別の補完である。援助者と受け手を取り違えず、喜びの観念が十全であることはこの別証では結論しない。',
r'''\begin{gathered}
\inferrule{\text{命題37}}
 {\text{同じ善 }x\text{ を自分にも欲する理性的努力}}
 {\mathrm{WantsOther}(h,r,x)}\\[.5em]
\inferrule{\color{added}\text{目撃した援助が同じ努力を助ける}}
 {\mathrm{WantsOther}(h,r,x)\quad\text{別の援助者が受け手に同じ善を与える}}
 {\mathrm{Sustains}(h,k,x,q,t)}\\[.5em]
\inferrule{\text{感情定義19と}\color{added}\text{同じ援助者に帰される喜び}}
 {\mathrm{Sustains}(h,k,x,q,t)\quad\text{その援助者が他者に益した}}
 {\exists e\,\mathrm{Favor}(h,k,r,x,e,t)}
\end{gathered}''','ThroughIIIEmbodied.IV51Aliter','Ethica/Closed/ActiveFavor.lean')

edit('IV','命題52','IV.52',
r'''\begin{gathered}
\Gamma_{52}(h,g,i,\vec p,o,t)\to
 \exists x\,\bigl[\mathrm{Content}_t(h,x)\land\mathrm{Reason}_t(h,x)
 \land\mathrm{Acts}(h,x)\land\mathrm{Certain}(h,i)\\[-.25em]
 {}\land\mathrm{Top}_t(h,x)
 \land\forall y\,[(\mathrm{Content}_t(h,y)\land\mathrm{Top}_t(h,y))
 \to\mathrm{Reason}_t(h,y)]\bigr],\\[-.25em]
\mathrm{Top}_t(h,y):=\forall z\,(\mathrm{Content}_t(h,z)\to z\preceq y).
\end{gathered}''',
'第二部命題40・34・43を同一の観念に適用し、第三部命題1で同じ作用が能動になることを示す。第三部命題53で用いた喜びの生成と判明さの比較を再利用する。理性から自己満足が生じうることと、最高位に理性からでない候補が並ばないことは別の結論である。後者には非理性的な候補との判明さの厳密な差が要る。順位は同一人物の同じ時点における比較で、数値尺度でも最高位の一意性でもない。原文の第三部命題3をそのまま呼ぶのではなく、同じ観念と作用を対応づけて第三部命題1を用いる。 合理的な自己観照があり得て、そこから自己満足が生じることと、それだけが最高の強度を持つことは別である。ある理性的な自己満足に他が及ばないことを言うには比較が要る。非理性的なものが同じ強度で並ぶ場合は、合理的なものが極大であることを否定しないが、「それだけ」という限定を否定する。 共通モデルに自己認識と十全な反省はあるが、当の観念に由来する喜びを確認できなかった。自己満足の順位までは比較しない。',
r'''\begin{gathered}
\inferrule{\text{第二部命題40・34・43}}
 {\text{当の自己観想の観念 }i\text{ に十全な前提がある}}
 {\mathrm{Adequate}(i)\land\mathrm{Certain}(h,i)}\\[.45em]
\inferrule{\text{第三部命題53の喜びと}\ \color{added}\text{当の観念への帰属}}
 {\text{理性に従う自己観想}}
 {\exists x\,(\mathrm{Content}_t(h,x)\land\mathrm{Reason}_t(h,x))}\\[.45em]
\inferrule{\text{第三部命題1}}
 {\mathrm{Adequate}(i)\quad i\text{ が当の作用 }x\text{ を生じる}}
 {\mathrm{Acts}(h,x)}\\[.45em]
\inferrule{\text{第三部命題53の順序移送と}\ \color{added}\text{候補の判明さの比較}}
 {\mathrm{Content}_t(h,y)\quad\text{理性に従う側の自己満足 }x}
 {y\preceq x}\\[.45em]
\inferrule{\text{背理法 }(1)}
 {\inferrule{\color{added}\text{非理性的な候補との厳密な差}}
  {[\neg\mathrm{Reason}_t(h,y)]^{1}\quad\mathrm{Content}_t(h,y)
   \quad\mathrm{Top}_t(h,y)}
  {\bot}}
 {\mathrm{Reason}_t(h,y)}
\end{gathered}''','ThroughIIIEmbodied.IV52','Ethica/Closed/RationalSelfSatisfaction.lean')

edit('IV','命題53','IV.53',
r'''\begin{gathered}
\Gamma_{53}(h,x,t)\land\mathrm{Humility}_t(h,x)\to
 \mathrm{Passion}(h,x)\land\neg\mathrm{Virtue}(h,x)
 \land\neg\mathrm{ReasonDirects}(h,x)\\[-.25em]
 {}\land\exists q\,(\mathrm{AffirmsOwnPower}_t(h,q)\land\mathrm{Blocks}_t(h,q,x)).
\end{gathered}''',
'自分の無力を観じたことが悲しみの原因である場合だけを謙卑とする。第三部命題55で妨げられた努力を確かめ、同じ悲しみが受動であることから徳と理性的由来を退ける。より強いものを理解して自分の力の限界を知るという原文の対照経路は、謙卑と同一視せず、この式で証明した範囲にも含めない。 自分の力に限界があると十全に知ることと、力が妨げられたため悲しむことは両立する。ただし、同じ悲しみが十全な認識だけから出たなら能動となり、第三部命題59に反する。この因果上の限定で、謙卑は理性そのものから生じないと結論できる。 共通モデルでは十全な理解と悲しみが一人のうちに両立するが、その理解は当の悲しみを生む観念ではない。悲しみを自分の無力の認識とは同定しない。',
r'''\begin{gathered}
\inferrule{\text{感情定義26・第三部命題55}}
 {\mathrm{Humility}_t(h,x)\quad\text{有限な主体}}
 {\exists q\,(\mathrm{AffirmsOwnPower}_t(h,q)\land\mathrm{Blocks}_t(h,q,x))}\\[.45em]
\inferrule{\text{第三部命題59の共有条件、第四部の徳・理性の条件}}
 {\text{定義26による、当の作用 }x\text{ の悲しみ}}
 {\mathrm{Passion}(h,x)\land\neg\mathrm{Virtue}(h,x)
   \land\neg\mathrm{ReasonDirects}(h,x)}
\end{gathered}''','ThroughIIIEmbodied.IV53','Ethica/Closed/SelfLimitationAffects.lean')

edit('IV','命題54','IV.54',
r'''\begin{gathered}
\Gamma_{54}(h,d,x,t)\land\mathrm{Remorse}_t(h,d,x)\to
 \mathrm{Passion}(h,x)\land\neg\mathrm{Virtue}(h,x)
 \land\neg\mathrm{ReasonDirects}(h,x)\\[-.25em]
 {}\land\exists q,u\,(\mathrm{Earlier}(u,t)\land\mathrm{Desire}_u(h,q)
 \land\mathrm{LedToDeed}_u(h,d,q)\land\mathrm{Passion}(h,q)).
\end{gathered}''',
'行為を自由な決意によって行ったと思うことと、その行為についての悲しみを同じ後悔に求める。命題53と同じ判定を後の悲しみに適用する。先に歪んだ欲望に屈して同じ行為に及んだことは、感情定義27の文言だけからは出ないため、別の補完前提を置く。行為の良し悪しを正しく判断できるかは別問題である。 ある行為を後悔することから、その行為の以前の欲望も本人を圧倒した悪い欲望だったとはいえない。現在の悲しみと以前の欲望という二つの局面のうち、第二の悲しみに当たる側は定義にあるが、第一の欲望の悪さは別に確認する必要がある。 共通モデルで先にめざした行為105は能動として確認されず、後の贈与106とは別である。その後の悲しみがあっても、先の欲望が当の贈与を引き起こしたことにはならない。',
r'''\begin{gathered}
\inferrule{\text{感情定義27、命題53と同じ悲しみの判定}}
 {\mathrm{Remorse}_t(h,d,x)}
 {\mathrm{Passion}(h,x)\land\neg\mathrm{Virtue}(h,x)
   \land\neg\mathrm{ReasonDirects}(h,x)}\\[.45em]
\inferrule{\color{added}\text{同じ行為に先行する欲望への服従}}
 {\mathrm{Remorse}_t(h,d,x)}
 {\exists q,u\,(\mathrm{Earlier}(u,t)\land\mathrm{Desire}_u(h,q)
 \land\mathrm{LedToDeed}_u(h,d,q)\land\mathrm{Passion}(h,q))}
\end{gathered}''','ThroughIIIEmbodied.IV54','Ethica/Closed/SelfLimitationAffects.lean')

edit('IV','命題55','IV.55',
r'''\Gamma_{55}(h,s)\land\mathrm{Distorted}(h,s)
 \to \forall k\,(\mathrm{Eligible}(k)\to k\preceq_{\mathrm{ignorance}}h).''',
'高慢と自己卑下の方向を区別し、感情定義28・29の過大・過小評価を同じ候補群で扱う。片方向で最も偏っていることだけから、反対方向の候補よりも無知であることまでは従わない。両方向での比較を入力とし、自己評価の偏りの順位を自己についての無知の順位へ移す条件を分けた。両方の感情を持たない候補も、別条件で比較する。 共通モデルでは一つの過大な自己評価と、変状を通じた自己認識が同じ人のうちに両立する。比較可能な複数人の無知の順位は得ていない。',
r'''\begin{gathered}
\inferrule{\color{added}\text{評価の偏りから自己無知の順序へ}}
 {\mathrm{Distorted}(k,r)\quad \mathrm{Distorted}(h,s)
  \quad (k,r)\preceq_{\mathrm{distortion}}(h,s)}
 {k\preceq_{\mathrm{ignorance}}h}\\[.45em]
\inferrule{\color{added}\text{二つの偏りに該当しない候補の比較}}
 {\mathrm{Eligible}(k)\quad\mathrm{Distorted}(h,s)
   \quad\forall r\,\neg\mathrm{Distorted}(k,r)}
 {k\preceq_{\mathrm{ignorance}}h}
\end{gathered}''','ThroughIIIEmbodied.IV55','Ethica/Closed/DistortedSelfKnowledge.lean')

edit('IV','命題56','IV.56',
r'''\begin{gathered}
\Gamma_{56}(h,g,s)\land\mathrm{Distorted}(h,s)\to
 (\forall e\,\neg\mathrm{Virtue}(h,e))\\[-.25em]
 {}\land\forall k\,(\mathrm{Eligible}(k)\to k\preceq_{\mathrm{incapacity}}h).
\end{gathered}''',
'命題55から最大の自己無知を導く。徳ある作用があると仮定し、同じ作用で自己保存の努力（命題22の系）と理性的由来（命題24）を得る。第二部命題43は同じ真なる観念について確実性を与えるが、その観念が当の理性的作用を自己に表し、反省が自己保存の基礎の認識になることは別条件である。徳ある作用がないことを無力の最大性に移す際も、比較範囲と規約を明示する。 自分について大きな誤解があることは、どの理性的な行為についても自分が何をしているか知らないことを含まない。一部の十全な自己知が残る例では、無知の大きさを無力さの極大に移すには、認識と行為の範囲全体を結ぶ条件が要る。 共通モデルで、その過大評価を持つ当人には、十全な観念から生じ、自己保存の努力に即した能動106もある。過大評価一例をあらゆる仕事における無力に広げない。',
r'''\begin{gathered}
\inferrule{\text{命題22の系・命題24}}
 {[\mathrm{Virtue}(h,e)]^1}
 {\mathrm{EffortOfPersistence}(h,e)\land\mathrm{ReasonDirects}(h,e)}\\[.45em]
\inferrule{\text{第二部命題43と}\ \color{added}\text{同じ理性的作用の真なる表象}}
 {\mathrm{ReasonDirects}(h,e)}
 {\exists i\,(\mathrm{ViaIdea}(h,i,e)\land\mathrm{Certain}(h,i))}\\[.45em]
\inferrule{\text{背理法 }(1)}
 {\inferrule{\text{命題55と}\ \color{added}\text{自己無知と当の作用の反省}}
  {\text{最大の自己無知}\quad\text{同じ作用・観念の反省}}
  {\bot}}
 {\neg\mathrm{Virtue}(h,e)}\\[.45em]
\inferrule{\color{added}\text{徳ある作用の不在と無力の順位}}
 {\forall e\,\neg\mathrm{Virtue}(h,e)\quad\mathrm{Eligible}(k)}
 {k\preceq_{\mathrm{incapacity}}h}
\end{gathered}''','ThroughIIIEmbodied.IV56','Ethica/Closed/DistortedSelfKnowledge.lean')

edit('IV','命題56の系','IV.56c',
r'''\Gamma_{56c}(h,g,s)\land\mathrm{Distorted}(h,s)\to
 \forall k\,(\mathrm{Eligible}(k)\to k\preceq_{\mathrm{liability}}h).''',
'命題56で無力の順位を得た同じ候補を比較する。精神の無力の順位を感情に左右されやすい傾向の順位へ移す条件を明示し、個別の感情の強度比較とは区別する。',
r'''\inferrule{\text{命題56と}\ \color{added}\text{無力から感情への従属性}}
 {k\preceq_{\mathrm{incapacity}}h\quad\mathrm{Eligible}(k)}
 {k\preceq_{\mathrm{liability}}h}''','ThroughIIIEmbodied.IV56c','Ethica/Closed/DistortedSelfKnowledge.lean')

edit('IV','命題57','IV.57',
r'''\begin{gathered}
\Gamma_{57}(h,g,b,f,k,x,t)\to
 \mathrm{Distorted}(h,\mathrm{Above})\land\mathrm{Love}_t(h,f)\\[-.25em]
 {}\land\mathrm{Hate}_t(h,k)\land\mathrm{Avoids}_t(h,k).
\end{gathered}''',
'第三部命題12・13の現行の画像と努力の経路を、同じ高慢な自己像に適用する。追従による喜びを当の追従者に、抵抗する訂正による悲しみを当の寛大な人に帰属させる条件を別々に置く。さらに「憎む」と「避ける」を区別する。正当に評価されたことだけから憎しみや回避は生じない。 へつらう人の評価が自己像を支えるからその評価を好むとしても、それとは別の理由で率直な人との交際を好みうる。高慢を保つ努力から、相手の評価ではなく相手の存在そのものへの愛憎に移るには、その同じ相手への帰属と競合する理由の扱いが要る。 共通モデルでは108による称賛の内容120を自分に帰して過大評価しても、称賛する108には悲しみが帰属しうる。評価内容とその人への感情を同一視しない。',
r'''\begin{gathered}
\inferrule{\text{第三部の画像と努力（命題12・13）}}
 {\text{自己についての当の像 }x\text{ が喜びを伴う}}
 {\mathrm{AffirmsOwnImage}_t(h,x)}\\[.45em]
\inferrule{\text{愛の定義と}\ \color{added}\text{追従者に帰される喜び}}
 {\mathrm{AffirmsOwnImage}_t(h,x)\quad\text{追従者が当の像を支える}}
 {\mathrm{Love}_t(h,f)}\\[.45em]
\inferrule{\color{added}\text{当の訂正者からの離反}}
 {\inferrule{\text{憎しみの定義と}\ \color{added}\text{訂正者に帰される悲しみ}}
  {\mathrm{AffirmsOwnImage}_t(h,x)\quad\text{正しい評価に本人が抵抗する}}
  {\mathrm{Hate}_t(h,k)}}
 {\mathrm{Avoids}_t(h,k)}
\end{gathered}''','ThroughIIIEmbodied.IV57','Ethica/Closed/PraiseAndCompany.lean')

edit('IV','命題58','IV.58',
r'''\Gamma_{58}(h,e,i,t)\to\exists x\,
 [\mathrm{Glory}_t(h,e,x)\land\mathrm{ReasonDirects}(h,e)].''',
'第四部命題24の現行経路で、十全な観念から生じた同じ行いが理性に従うことを確かめる。第四部命題37備考1がいう理性的に友愛を結ぼうとする願いについて、同じ行いが称賛されると思い、その行いを喜ぶ条件を別に置く。感情定義30が求めるのは称賛の観念を伴う当の喜びであり、実際に称賛されたことではない。この条件付きの例は、栄誉一般が理性的であることや、喜びの作用そのものが能動であることまでは示さない。 理性的な人が行為を称賛することと、称賛を喜ぶ本人の感情が理性から生じることは別である。両方の主体を分けると、称賛にふさわしい行為があることだけではこの喜びの十全な原因を与えない。 共通モデルで称賛を受け入れる喜び51と、理性に導かれる能動106は別である。実際にある能動の根拠を、称賛への喜びの根拠に移せない。',
r'''\begin{gathered}
\inferrule{\text{第四部命題24（同じ観念と作用）}}
 {\mathrm{Adequate}(i)\quad i\text{ が当の行い }e\text{ を生じる}}
 {\mathrm{ReasonDirects}(h,e)}\\[.45em]
\inferrule{\text{感情定義30と}\ \color{added}\text{称賛を思う同じ行いの喜び}}
 {\inferrule{\text{命題37備考1の範囲と}\ \color{added}\text{友愛を望む行いへの称賛の観念}}
  {\mathrm{ReasonDirects}(h,e)\quad\text{他者と友愛を結ぼうとする}}
  {\mathrm{ImaginesPraised}_t(h,e)}}
 {\exists x\,\mathrm{Glory}_t(h,e,x)}
\end{gathered}''','ThroughIIIEmbodied.IV58','Ethica/Closed/PraiseAndCompany.lean')

edit('IV','命題59','IV.59',
r'''\begin{gathered}
\Gamma_{59}(h,x,o,t,c)\land\mathrm{DeterminedByPassion}_t(h,x,o)
 \to \mathrm{Passion}(h,x)\\[-.25em]
 {}\land\exists e\,(\mathrm{SameOperation}_t(h,e,o)
 \land\mathrm{IndependentOf}_t(h,e,x)\land\mathrm{ReasonDirects}(h,e)).
\end{gathered}''',
'悲しみ、行為力を狭める喜び、行為力を助ける喜び、欲望を区別する。前三者で原文の命題41・43に対応する感情の効果は分類の条件とし、それだけから同じ動作が可能だとはしない。欲望の枝では第三部命題6から努力を得る。いずれも同じ動作が前の受動なしにできる条件と、その動作が理性的な目的に適合する条件を分け、第四部命題24の経路で新しい作用の理性的な由来を得る。受動をそのまま理性的と呼ばず、動作の型が同じことと作用が同一であることも区別する。 理性的な仕方でも同じ身体運動はできるという読みと、動機や対象まで含む同じ行為ができるという読みを分ける。受動を取り去っても運動の形が残ることは、動機を含む行為もそのまま理性によって生じうることを保証しない。原文の備考には前者を支える例がある。 共通モデルで同じ人の能動106と受動5は、別々の観念から生じる別々の作用である。動機を変えても全く同じ作用が出せるという証拠にはならない。',
r'''\begin{gathered}
\inferrule{\text{場合分け・第三部命題6（欲望）}}
 {\begin{gathered}\text{悲しみ／狭める喜び／助ける喜び／欲望}\\
 \color{added}\text{悲しみなしで同じ動作が可能}\quad
 \color{added}\text{行為力を狭める喜びから動作を切り離す}\\
 \color{added}\text{助ける喜びから動作を切り離す}\quad
 \color{added}\text{欲望の動作を独立に保つ}\end{gathered}}
 {\mathrm{IndependentAvailability}_t(h,x,o)}\\[.45em]
\inferrule{\text{命題24と}\ \color{added}\text{前の受動なしの同じ動作へ向かう十全な観念}}
 {\mathrm{IndependentAvailability}_t(h,x,o)
  \quad\mathrm{RationalEndFits}_t(h,o)}
 {\exists e\,(\mathrm{SameOperation}_t(h,e,o)
 \land\mathrm{IndependentOf}_t(h,e,x)\land\mathrm{ReasonDirects}(h,e))}
\end{gathered}''','ThroughIIIEmbodied.IV59','Ethica/Closed/ReasonForSameOperation.lean')

edit('IV','命題59の別証明','IV.59a',
r'''\begin{gathered}
\Gamma_{59a}(h,g,b,k,x,z,o,p,t)\to
 \exists e\,(\mathrm{SameOperation}_t(h,e,o)\\[-.25em]
 {}\land\mathrm{IndependentOf}_t(h,e,x)\land\mathrm{ReasonDirects}(h,e)).
\end{gathered}''',
'命題45の系1は憎しみに基づく同じ側面を善としない。動作を保ちながら別の目的が正当である場合に限り、その目的を善と判定する。命題19の善を求める枝でその目的への志向を得て、同じ動作の独立な可能性がある場合に命題59と同じ理性的経路を用いる。善でない原因を除くだけで、任意の動作が正当になったり可能になったりするわけではない。',
r'''\begin{gathered}
\inferrule{\text{命題19の肯定枝と}\ \color{added}\text{別の目的の善の判定}}
 {\text{命題45の系1による当の憎しみの評価}
  \quad\text{同じ動作に正当な別の目的がある}}
 {\mathrm{SeeksFromNature}_t(h,z)}\\[.45em]
\inferrule{\text{命題24と}\ \color{added}\text{同じ動作が別の目的に適合する}}
 {\mathrm{SeeksFromNature}_t(h,z)\quad
   \mathrm{IndependentAvailability}_t(h,x,o)}
 {\exists e\,(\mathrm{SameOperation}_t(h,e,o)
 \land\mathrm{IndependentOf}_t(h,e,x)\land\mathrm{ReasonDirects}(h,e))}
\end{gathered}''','ThroughIIIEmbodied.IV59Aliter','Ethica/Closed/ReasonForSameOperation.lean')

edit('IV','命題60','IV.60',
r'''\begin{gathered}
\Gamma_{60}(h,b,p,x,d,t)\to
 \mathrm{PreserveLocal}_t(h,p,x)\\[-.25em]
 {}\land\neg\forall q\,(\mathrm{ProperPart}(q,b)\to
                   \mathrm{ConsidersUtility}_t(h,d,q)).
\end{gathered}''',
'同じ有限な真部分への局所的な喜びと悲しみを場合分けする。第三部命題6・7はその部分自身の保存の努力と本質を結ぶが、どちらの変状でどの欲望が生じ、他の部分の効用が考慮されないかは別の前提である。考慮しないことは、たまたま全体にも役立つ場合を排除せず、より良い行いが実行可能であることも要求しない。原文の第四部命題6・第三部命題12に対応する因果と像の段階は、この定理では局所関係として明示する。 欲望が局所の変状から始まることと、その同じ欲望のなかで全身の利益に配慮しないことは別である。局所の維持と全身の利益が両立し、両者に配慮する場合を排除するには、欲望の由来がその目的の範囲を尽くすという条件が要る。 共通モデルで身体部分108は身体4への作用の原因になるが、実際に認めた欲望は対象120へ向く。また身体4に善がある。この三つから、当の欲望が部分だけを保存しようとするとはいえない。',
r'''\begin{gathered}
\inferrule{\text{第三部命題6・7と}\ \color{added}\text{強まった部分が局所の状態を保つ}}
 {\text{同じ部分の保存の努力}\quad\text{外因による局所の喜び}}
 {\mathrm{PreserveLocal}_t(h,p,x)}\\[.45em]
\inferrule{\text{第三部命題6・7と}\ \color{added}\text{弱まった部分による局所への固定}}
 {\text{同じ部分の保存の努力}\quad\text{外因による局所の悲しみ}}
 {\mathrm{PreserveLocal}_t(h,p,x)}\\[.45em]
\inferrule{\color{added}\text{同じ局所の欲望が他の部分の効用を考慮しない}}
 {\mathrm{PreserveLocal}_t(h,p,x)\quad\text{当の変状に由来する欲望 }d}
 {\exists q\,(\mathrm{ProperPart}(q,b)\land
      \neg\mathrm{ConsidersUtility}_t(h,d,q))}
\end{gathered}''','ThroughIIIEmbodied.IV60','Ethica/Closed/ScopeOfDesire.lean')

edit('IV','命題61','IV.61',
r'''\begin{gathered}
\Gamma_{61}(h,d,z,i,t)\to
 \neg\exists o\,[\mathrm{SeeksFor}_t(h,d,o,z)
             \land\neg\mathrm{ExecutableFromOwnPower}(h,o,z)].
\end{gathered}''',
'理性から出る同じ欲望について、当の目的のために求める作用が同じ人自身の本質に属することを前提として明示する。第三部命題7により、その作用は当人の保存の力の側にも属するため、自らの力ではできない作用を同じ目的のために求めるとは言えない。「過剰」をこの矛盾で捉え、欲望の強さを数値にしない。外的条件の妨害がなくなることや、目的が必ず実現することは別である。 欲望とそれを生む力を同じ尺度・同じ作用で測り、欲望が当の力の範囲内にあるなら、同じ力を越えないことは従う。他の働きを過度に圧迫するという意味の過剰まで排除するには、その評価をこの能力の尺度に移せるかを別に確認する。 共通モデルで十全な観念から自己保存の働き106は生じるが、記録された欲望の対象は120である。同じ結果について欲望の強さを比較した事例ではない。',
r'''\begin{gathered}
\inferrule{\text{命題24（同じ観念と作用）}}
 {\mathrm{Adequate}(i)\quad i\text{ が当の欲望 }d\text{ を生じる}}
 {\mathrm{ReasonDirects}(h,d)}\\[.45em]
\inferrule{\text{第三部命題7と}\ \color{added}\text{同じ目的に使える保存の作用}}
 {\inferrule{\color{added}\text{理性的欲望が自分の本質の作用を求める}}
  {\mathrm{ReasonDirects}(h,d)\quad\mathrm{SeeksFor}_t(h,d,o,z)}
  {\text{当の動作を表す、自己の本質の作用}}}
 {\mathrm{ExecutableFromOwnPower}(h,o,z)}
\end{gathered}''','ThroughIIIEmbodied.IV61','Ethica/Closed/ScopeOfDesire.lean')

edit('IV','命題62','IV.62',
r'''\begin{gathered}
\Gamma_{62}(g,h,x,i,j,u,v)\to
 \mathrm{RationalProfile}(h,x,i)\land\mathrm{RationalProfile}(h,x,j)\\[-.25em]
 {}\land\forall m\,(\mathrm{GenuineMark}(m)\to
   (\mathrm{HasMark}(i,m)\leftrightarrow\mathrm{HasMark}(j,m))).
\end{gathered}''',
'同じ実在する対象を第二種の認識で捉える二つの観念について、時間ラベルを参照せずに永遠の相・真・確実性・十全性を得る。第二部命題44の系2は命題41を経由し、命題43は各観念の確実性を保証する。「同様に動かされる」はこの理性的な認識の一致として形式化する。観念自体の同一性、実際の存在時の決定、感情や確信の数値的な等しさは出ない。 時にかかわらず認識の確かさが同じであっても、当の認識によって生じる感情の強さまで同じとは限らない。原文は「理性によるかぎり」を限定とするため、想像が別に加わる情動ではなく、同じ理性的作用の確かさが同じ情動の比較を決めるかが焦点である。 共通モデルの十全な観念は対象6の本質を表し、同じ対象の時点での存在を表すものではない。同じ観念の十全性を三つの時点に振り分けた証拠にはならない。',
r'''\begin{gathered}
\inferrule{\text{第二部命題44の系2（命題41を経由）}}
 {i,j\text{ は同じ対象についての第二種の認識}}
 {\text{どちらも真で、同じ対象を永遠の相のもとに捉える}}\\[.45em]
\inferrule{\text{第二部命題43・定義4}}
 {\text{それぞれの観念がこの人において十全で真である}}
 {\text{それぞれが確実で、同じ真正な標識を満たす}}
\end{gathered}''','ThroughIIConstitution.IV62','Ethica/Closed/RationalTimeAndFear.lean')

edit('IV','命題63','IV.63',
r'''\begin{gathered}
\Gamma_{63}(h,f,e,z,i,t,r)\to
 \bigl[\mathrm{MovedByFear}_t(h,f,e)\land\mathrm{DoesGoodToAvoid}_t(h,e,z)\\[-.25em]
 {}\land\neg\mathrm{ReasonDirects}(h,f)\bigr].
\end{gathered}''',
'恐れを、疑わしい過去または未来の出来事についての不安定な悲しみとして同じ感情に固定する。第三部命題59で同じ恐れの理性的由来を退ける。恐れを感じる人が、それとは別の理由によって同じ動作を選ぶ可能性は排除しない。 同じ選択を理性的比較と恐れに割り当てる試験では、選択だけから動機を復元できない。共通モデルでも悲しみ52を当の理性的作用とは同定できない。',
r'''\inferrule{\neg\text{導入 }(1)}
 {\inferrule{\text{第三部命題59}}
  {\begin{gathered}
   \text{恐れは悲しみ（感情定義13）}\\[-.2em]
   [\mathrm{ReasonDirects}(h,f)]^1\to\mathrm{Acts}(h,f)
   \end{gathered}}
  {\bot}}
 {\neg\mathrm{ReasonDirects}(h,f)}''','ThroughIIIEmbodied.IV63','Ethica/Closed/RationalTimeAndFear.lean')

edit('IV','命題63の系','IV.63c',
r'''\begin{gathered}
\Gamma_{63c}(h,g,b,d,e,z,i,o,t)\to
 \mathrm{DirectlyPursues}_t(h,d,e)\land\mathrm{IndirectlyAvoids}_t(h,d,z)\\[-.25em]
 {}\land\neg\mathrm{Excess}_t(h,d,e).
\end{gathered}''',
'同じ理性的欲望が、善い目的に直接向かい、その結果として当の害を防ぐ場合を扱う。命題19の肯定枝を用い、命題61は同じ目的についての欲望の過剰を排除する。ただし、命題61は欲望についての定理で、喜び一般の過剰を排除しない。原文の命題8から善を知るまでの過程も、第三部命題59から喜びだけを唯一の原因とする過程も、この経路では証明せず、当の善を理性で認めることを条件にする。',
r'''\begin{gathered}
\inferrule{\text{命題19・24と}\ \color{added}\text{同じ善への直接の欲望}}
 {\text{当の目的が善だと知る}\quad\text{同じ欲望が理性に由来する}}
 {\mathrm{DirectlyPursues}_t(h,d,e)}\\[.45em]
\inferrule{\color{added}\text{害の回避は同じ追求の帰結}}
 {\mathrm{DirectlyPursues}_t(h,d,e)\quad\text{この善の追求が当の害を防ぐ}}
 {\mathrm{IndirectlyAvoids}_t(h,d,z)}\\[.45em]
\inferrule{\text{命題61}}
 {\text{当の欲望の原因が十全で、目的が同じ}}
 {\neg\mathrm{Excess}_t(h,d,e)}
\end{gathered}''','ThroughIIIEmbodied.IV63c','Ethica/Closed/RationalTimeAndFear.lean')

edit('IV','命題64','IV.64',
r'''\begin{gathered}
\Gamma_{64}(h,g,b,e,o)\land\mathrm{Bad}(h,e)\to
 \exists i,k\,\bigl[\mathrm{Represents}(i,b,o)\land
 \mathrm{Obj}(k)=\mathrm{Ex}(\mathrm{Mode}(i))\\[-.25em]
 {}\land\mathrm{Conscious}(h,i,k)\land\mathrm{Perceives}(h,i)
 \land\neg\mathrm{Adequate}(i)\bigr].
\end{gathered}''',
r'命題8を呼び、当の身体変状の観念と、その観念を意識する別の観念を取り出す。第一の観念が、身体 $b$ の作用 $o$ に即したその同じ受動を生じさせると対応づけると、第三部命題1により、その観念が十全なら同じ作用が能動となって矛盾する。悲しみについての反省観念そのものの不十全性や、ふつうに害を予測して述べた判断の不十全性は、この式の結論ではない。原文の第二部命題29による認識への移行は、ここでは同一作用の対応として明示している。 悪を知ることが当の悲しみを感じ取る観念であり、その由来も同じ受動に限るなら、非十全な原因の道筋を追える。悲しみを実際に感じる観念と、その原因や害の関係を別に十全に理解する観念を混同しない。 共通モデルでは対象108の害と当の悲しみを照合できる。その身体変状を表す観念8は不十全だが、別の反省の観念219は十全である。この二つを悪の一つの観念として束ねない。',
r'''\begin{gathered}
\inferrule{\text{第四部命題8}}
 {\mathrm{Bad}(h,e)\quad\text{その同じ身体変状}}
 {\mathrm{Sad}(h,b,o,i)\land\mathrm{Conscious}(h,i,k)}\\[.45em]
\inferrule{\neg\text{導入 }(1)}
 {\inferrule{\text{第三部命題1と}\ \color{added}\text{第一の観念が当の受動を生じる}}
  {[\mathrm{Adequate}(i)]^1\quad\text{同じ受動的な悲しみ}}
  {\bot}}
 {\neg\mathrm{Adequate}(i)}
\end{gathered}''','ThroughIIIAgency.IV64','Ethica/Closed/AwarenessAndChoice.lean')

edit('IV','命題64の系','IV.64c',
r'''\begin{gathered}
\Gamma_{64c}(h,g,b,e,o)\land
 [\forall i\,(\mathrm{Perceives}(h,i)\to\mathrm{Adequate}(i))]
 \to\neg\mathrm{Bad}(h,e).
\end{gathered}''',
'この身体変状に関する悪が認識されると仮定すると、命題64が当の人の不十全な観念を与える。同じ人の知覚する観念がすべて十全だという仮定と両立しない。ここでの悪は、命題8の判定を満たす悪であって、害を示す語を使えないという結論ではない。',
r'''\inferrule{\neg\text{導入 }(1)}
 {\inferrule{\text{命題64}}
  {[\mathrm{Bad}(h,e)]^1\quad\text{同じ身体変状の認識}}
  {\exists i\,(\mathrm{Perceives}(h,i)\land\neg\mathrm{Adequate}(i))}
 \quad \forall i\,(\mathrm{Perceives}(h,i)\to\mathrm{Adequate}(i))}
 {\neg\mathrm{Bad}(h,e)}''','ThroughIIIAgency.IV64c','Ethica/Closed/AwarenessAndChoice.lean')

edit('IV','命題65','IV.65',
r'''\begin{gathered}
\Gamma_{65}(h,p,q,u,v)\land\mathrm{Available}_u(h,p)
 \land\mathrm{Available}_v(h,q)\land (p,u)\succ_h(q,v)\\[-.25em]
 {}\to\mathrm{RationallyPrefers}(h,p,u,q,v).
\end{gathered}''',
'比較される二案がともに実行可能であるとき、相対的に良い方を選ぶ。大きい善と小さい悪はいずれも、この比較関係で優る方に当たる。善悪という名だけから順序を得ず、比較から相対的な善の判定と理性的な志向への移行を分ける。原文の命題63の系はこの移行の背景であり、選択関係へは追加の条件を置いている。選択した結果の実現は結論に含まない。 両方を選べない比較で、小さい善が大きい善を妨げるとき、小さい善はその比較では悪に数えられる。価値の大小だけでは、二つを同時に選べないとは限らない。小さい悪が大きい悪を免れさせる経路も、当の比較で相互に排他的であることを要する。 共通モデルで知覚される二つの働きを候補にし、一方を上位とする順序を明示して比較した。実際にその順位を観察から得たわけではない。',
r'''\begin{gathered}
\inferrule{\color{added}\text{比較で優る案の相対的な善}}
 {\mathrm{Available}_u(h,p)\quad\mathrm{Available}_v(h,q)\quad(p,u)\succ_h(q,v)}
 {\mathrm{RelativelyGood}(h,p,u,q,v)}\\[.45em]
\inferrule{\color{added}\text{相対的な善を選ぶ}}
 {\mathrm{RelativelyGood}(h,p,u,q,v)\quad\text{ともに実行可能}}
 {\mathrm{RationallyPrefers}(h,p,u,q,v)}
\end{gathered}''','FeasibleChoiceOrder.IV65','Ethica/Closed/AwarenessAndChoice.lean')

edit('IV','命題65の系','IV.65c',
r'''\Gamma_{65c}(h,p,q)\to
 \mathrm{RationallyPrefers}(h,p,\mathrm{present},q,\mathrm{present}).''',
'小さい悪を引き受けて大きい善を得る案と、小さい善のために大きい悪を招く案を、全体として比較する。前者を選び後者を退ける関係を命題65に接続するには、その二つがともに可能で、完全な案同士では前者が優るという条件が要る。孤立した利益だけの比較や、善悪の数値の加算は使わない。',
r'''\inferrule{\text{命題65と}\ \color{added}\text{混合した二案全体の順位}}
 {\text{小さい悪を払う案 }p\quad
  \text{小さい善の代わりに大きい悪を招く案 }q\quad\text{双方が可能}}
 {\mathrm{RationallyPrefers}(h,p,\mathrm{present},q,\mathrm{present})}''','FeasibleChoiceOrder.IV65c','Ethica/Closed/AwarenessAndChoice.lean')

edit('IV','命題66','IV.66',
r'''\begin{gathered}
\Gamma_{66}(g,h,x,p,q,i,j)\to\\[-.25em]
 \bigl((p,P)\succ_h(q,P)\ \to\ \mathrm{RationallyPrefers}(h,p,F,q,P)\bigr)\\[-.25em]
 {}\land\bigl((q,P)\succ_h(p,P)\ \to\ \mathrm{RationallyPrefers}(h,q,P,p,F)\bigr).
\end{gathered}''',
'未来の案を p、現在の案を q とする。まず命題62により、同じ対象に対応する p の二つの表象の永遠の相・確実性・真正な標識を照合する。比較上の順位がその時ラベルの変更で保たれることは、認識の同等性だけから出ないので、別の補完前提にする。大きい未来の善を選ぶ場合は p を優先し、小さい現在の悪を選ぶ場合は q を優先する。実行可能性は p が未来、q が現在という実際の時ラベルで別々に確認し、両枝とも命題65に適用する。 理性だけを考え、同じ条件のもとで未来の対象と現在の対象を比べられるなら、現在と仮定したときの大小の判断を未来の場合にも移せる。不確かな実現時期をもつ選択の予測としてではなく、原文が置く理性的な同一比較の結論である。 比較の順位を変えずに一方を未来へ置く試験では、選好が保たれる。同じ選択に別の動機も割り当てられるので、選択だけから理性を認定しない。順位の時間中立性自体はこの試験の条件である。',
r'''\begin{gathered}
\inferrule{\text{命題65と}\ \color{added}\text{比較の第一項を未来へ移す}}
 {\text{命題62の同じ対象・同じ理性的認識}
  \quad(p,P)\succ_h(q,P)\quad\text{両案が可能}}
 {\mathrm{RationallyPrefers}(h,p,F,q,P)}\\[.55em]
\inferrule{\text{命題65と}\ \color{added}\text{比較の第二項を未来へ移す}}
 {\text{命題62の同じ対象・同じ理性的認識}
  \quad(q,P)\succ_h(p,P)\quad\text{両案が可能}}
 {\mathrm{RationallyPrefers}(h,q,P,p,F)}
\end{gathered}''','ThroughIIConstitution.IV66','Ethica/Closed/ChoiceAcrossTime.lean')

edit('IV','命題66の系','IV.66c',
r'''\begin{gathered}
\Gamma_{66c}(h,p,q,r,s)\to
 \mathrm{RationallyPrefers}(h,p,P,q,P)\\[-.25em]
 {}\land\mathrm{RationallyPrefers}(h,s,P,r,P).
\end{gathered}''',
'現在の小さい悪を払ってより大きな未来の善を得る案 p を、代案 q より選ぶ。他方、現在の小さい善を得ても大きい未来の悪を招く案 r は、代案 s に劣る。ここには二つの独立した比較があり、いずれも現在選べる案を、未来の帰結を含む全体で比較する。命題65の系と同じ比較方法で命題65を使う。符号付きの数値の加算も、未来に実際にその出来事が起こる保証も前提にしない。',
r'''\begin{gathered}
\inferrule{\text{命題65と}\ \color{added}\text{小さい費用を払う案全体が優る}}
 {\text{小さい現在の悪と大きい未来の善}\quad p,q\text{ は現在可能}}
 {\mathrm{RationallyPrefers}(h,p,P,q,P)}\\[.55em]
\inferrule{\text{命題65と}\ \color{added}\text{大きい害を招く案全体が劣る}}
 {\text{小さい現在の善と大きい未来の悪}\quad r,s\text{ は現在可能}}
 {\mathrm{RationallyPrefers}(h,s,P,r,P)}
\end{gathered}''','FeasibleChoiceOrder.IV66c','Ethica/Closed/ChoiceAcrossTime.lean')

edit('IV','命題67','IV.67',
r'''\begin{gathered}
\Gamma_{67}(h,g,b,f,a,z,d,e,i,j,o,t,r)\to
 \mathrm{DeathTopic}(h,z)\land\operatorname{obj}(j)=\operatorname{ex}(z)\\[-.25em]
 {}\land\neg\mathrm{MovedByFear}_t(h,f,a)
 \land\mathrm{DirectlyPursues}_t(h,d,e)
 \land\mathrm{IndirectlyAvoids}_t(h,d,z)\\[-.25em]
 {}\land\mathrm{MeditatesOnLife}_t(h)
 \land\mathrm{DeathNoHigherThanOtherConcerns}_t(h).
\end{gathered}''',
'同じ死の恐れに支配されることを命題63で退ける。別の欲望が生の善を直接に追求し、その帰結として危険を避けることを命題63の系と命題24で確認する。「死について最も考えない」は、実践で何を優先するかとして扱う。死についてまったく考えない、または考える時間を測ったという意味ではない。生の保存を直接に求めることから思索の優先順位に移る箇所は補完前提である。 死を恐れて行動しないことと、死について考えることが少ないことは別である。自由な人がよく生きるために死を合理的に考えることも排除されない。ただし末尾を、考える回数ではなく、知恵が何を目的にするかの対比として読む場合は、この例はその主張を退けない。 共通モデルには、生きることへの欲望と同じ人の理性的な自己保存の働きがある。この具体的な働きは悲しみの記録ではないが、当人が死について考えないこと一般まではいえない。',
r'''\begin{gathered}
\inferrule{\neg\text{導入 }(1)}
 {\inferrule{\text{命題63と}\ \color{added}\text{理性だけに導かれる範囲}}
  {[\mathrm{MovedByFear}_t(h,f,a)]^1\quad\text{同じ死の恐れ}}
  {\bot}}
 {\neg\mathrm{MovedByFear}_t(h,f,a)}\\[.45em]
\inferrule{\text{命題63の系と命題24}}
 {\text{同じ理性的欲望が生の善を求め、当の危険を防ぐ}}
 {\text{保存の直接の追求と、危険の間接的な回避}}\\[.45em]
\inferrule{\color{added}\text{生の保存から思索の優先順位へ}}
 {\text{保存の直接の追求}\quad\neg\mathrm{MovedByFear}_t(h,f,a)}
 {\mathrm{MeditatesOnLife}_t(h)\land
  \mathrm{DeathNoHigherThanOtherConcerns}_t(h)}
\end{gathered}''','ThroughIIIEmbodied.IV67','Ethica/Closed/FreeLifeAndAdequacy.lean')

edit('IV','命題68','IV.68',
r'''\begin{gathered}
\Gamma_{68}(h,g,t)\land\mathrm{BornAndStillFree}_t(h)\to\\[-.25em]
 [\neg\mathrm{FormsComparativeGood}_t(h)\land
  \neg\mathrm{FormsComparativeBad}_t(h)].
\end{gathered}''',
'生来の完全な自由が続くという仮定のもとで、当の人の知覚観念がすべて十全だと置く。比較上の悪の概念を当の意識された悲しみにつなぎ、命題64の系を適用する。「悪」と相関する意味の「善」の概念も同じ範囲では形成されない。現実の人に善の知識がないという一般命題ではない。 善悪が相対的な概念だということだけでは、悪を概念として持たない人が、有用であることもまったく考えられないとはいえない。命題の仮定が現実の人には成立しないとする備考と、仮にその仮定を置いた場合の概念の推論とは別である。 共通モデルの一人のうちには十全な理解と不十全な知覚がともにあり、害の判定もある。生来すべてを十全に認識するという仮定を満たした事例としては使えない。',
r'''\begin{gathered}
\inferrule{\text{命題64の系と}\ \color{added}\text{悪の概念に対応する意識経験}}
 {\text{生来の完全な自由という仮定と知覚観念の十全性}}
 {\neg\mathrm{FormsComparativeBad}_t(h)}\\[.45em]
\inferrule{\color{added}\text{この意味の善の概念が悪の概念を要求する}}
 {\neg\mathrm{FormsComparativeBad}_t(h)}
 {\neg\mathrm{FormsComparativeGood}_t(h)}
\end{gathered}''','ThroughIIIAgency.IV68','Ethica/Closed/FreeLifeAndAdequacy.lean')

edit('IV','命題68の備考（訳）','IV.68s',
r'''\Gamma_{68s}(h,g,t)\to\neg\mathrm{BornAndStillFree}_t(h).''',
'現実に産出された有限な人について、外からの変化が一切起こりえないことを完全な生来の自由の含意とする場合に限り、命題4でその仮定を退ける。日常の意味で人が自由になる可能性まで否定するわけではない。備考後半の物語的な解釈はこの定理の範囲外である。',
r'''\inferrule{\neg\text{導入 }(1)}
 {\inferrule{\text{第四部命題4と}\ \color{added}\text{生来の完全な自由の強い読み}}
  {[\mathrm{BornAndStillFree}_t(h)]^1\quad\text{現実に産出された有限な人}}
  {\bot}}
 {\neg\mathrm{BornAndStillFree}_t(h)}''','ThroughIIIAgency.IV68s','Ethica/Closed/FreeLifeAndAdequacy.lean')

edit('IV','命題69','IV.69',
r'''\begin{gathered}
\Gamma_{69}(w,v,h,g,a,f,d)\to
 \mathrm{Reckless}_w(h,a,d)\land\mathrm{Fears}_v(h,f,d)\\[-.25em]
 {}\land\exists x\,(\mathrm{Opposite}_w(h,x,a)\land\mathrm{Stronger}_w(h,x,a))\\[-.25em]
 {}\land\exists y\,(\mathrm{Opposite}_v(h,y,f)\land\mathrm{Stronger}_v(h,y,f))\\[-.25em]
 {}\land\forall z\,(\mathrm{Stronger}_w(h,z,a)
               \leftrightarrow\mathrm{Stronger}_v(h,z,f)).
\end{gathered}''',
'同じ危険について、無謀さと恐れがそれぞれ現に抑えられた場合を分け、命題7で各場合に反対でより強い感情を取り出す。原文の「等しく大きいと考えられうる」は、両方が数値的に常に等しいという意味ではない。比較可能な場合に閾値が等しいことを補い、同じ強さが両方の閾値を超えるかを比較する。対抗する感情の同一性や、二つの行為の同時実行は導かない。 抑えるべき感情の強さが同じであることと、回避と立ち向かう場合に実際に利用できる徳の最小の強さが同じであることは別である。両方で同じ下限を越える必要があっても、実現可能な対立の程度が異なる場合は残る。 共通モデルでは喜びと悲しみが等しい強さでも、受動が実際に抑えられるかは対抗作用が当の受動に届くかで変わる。恐れと大胆さを抑える二つの閾値を同じにする根拠にはならない。',
r'''\begin{gathered}
\inferrule{\text{命題7をそれぞれ適用}}
 {\text{同じ危険に関わる無謀さと恐れが各場合で抑えられた}}
 {\text{各場合に反対でより強い感情がある}}\\[.45em]
\inferrule{\color{added}\text{同じ危険で閾値を対応させる}}
 {\text{両方を同じ水準として比較できる}}
 {\forall z\,(\mathrm{Stronger}_w(h,z,a)
       \leftrightarrow\mathrm{Stronger}_v(h,z,f))}
\end{gathered}''','ThroughIIIAgency.IV69','Ethica/Closed/CourageAndGifts.lean')

edit('IV','命題69の系','IV.69c',
r'''\Gamma_{69c}(w,v,h,g,a,f,d,z)\to
 [\mathrm{RetreatWithinReason}_w(h,d,z)\land\mathrm{FaceWithinReason}_v(h,d,z)].''',
'命題69の同じ閾値を適用する。両方で実際に使える強さがあるとき、退くことも立ち向かうことも、条件に応じた同じ水準の剛毅による選択となりうる。必要な強さの存在を閾値の等しさだけで示してはいない。',
r'''\inferrule{\text{命題69と}\ \color{added}\text{同じ強さで可能な二つの選択}}
 {\text{当の強さが閾値を超え、両方の場合に使える}}
 {\mathrm{RetreatWithinReason}_w(h,d,z)\land\mathrm{FaceWithinReason}_v(h,d,z)}''','ThroughIIIAgency.IV69c','Ethica/Closed/CourageAndGifts.lean')

edit('IV','命題70','IV.70',
r'''\begin{gathered}
\Gamma_{70}(h,k,g,b,u,v,x,e,d,t,o,m)\land\mathrm{BindingDebt}_t(h,k,u)\\[-.25em]
 {}\land\mathrm{CanDeclineCourteously}_t(h,k,u)\to\mathrm{TendsToDecline}_t(h,k,u).
\end{gathered}''',
'同じ贈与について提供者が返礼を期待し、返礼不足だと思う場合に、第三部命題42を適用して当の提供者の悲しみを確認する。受け手が相手の善を求めることは命題37から別に得る。原文の「できるかぎり」に合わせ、期待に従属する関係を招き、かつ相手を不必要に傷つけずに辞退できる場合に、辞退する傾向を示す。すべての提供者が返礼を要求するわけではなく、断ることを無条件の義務ともしない。 無知な与え手でも、必ず見返りを期待するとは限らない。原文の備考も必要な助けを受ける場合、断って軽蔑に見える場合を除いている。避けるよう努めるという限定的な傾向と、すべての恩恵を拒む一般則とを同じにしない。 共通モデルでは好意による同じ贈与について、見返りを動機としない設定でも感謝を期待できる。期待の有無を贈与の動機と同一視しない。',
r'''\begin{gathered}
\inferrule{\text{第三部命題42}}
 {\text{当の提供者が同じ贈与への返礼を期待し、返礼不足と判断}}
 {\text{当の提供者の悲しみ}}\\[.45em]
\inferrule{\text{命題37と}\ \color{added}\text{友愛と判断を保つ丁寧な辞退}}
 {\text{相手にも善を欲する}\quad\text{同じ贈与に従属の懸念があり辞退できる}}
 {\mathrm{TendsToDecline}_t(h,k,u)}
\end{gathered}''','ThroughIIIEmbodied.IV70','Ethica/Closed/CourageAndGifts.lean')

edit('IV','命題70の備考（訳）','IV.70s',
r'''\Gamma_{70s}(h,k,g,u,e,d,t,o)\land\mathrm{NecessaryHelp}_t(h,k,u)
 \to\mathrm{CanAcceptWithoutSurrender}_t(h,k,u).''',
'備考のうち、必要な援助は受けてよいという例外だけを形式化する。命題37で相手の善への関心を得る。必要な援助を受けることと、相手の望む返礼に自らの判断を従わせることを分ける。提供者が返礼不足を思って悲しむことは、この定理では仮定しない。',
r'''\inferrule{\text{命題37と}\ \color{added}\text{必要な援助の受容と判断の独立}}
 {\text{相手にも善を欲する}\quad\mathrm{NecessaryHelp}_t(h,k,u)}
 {\mathrm{CanAcceptWithoutSurrender}_t(h,k,u)}''','ThroughIIIEmbodied.IV70s','Ethica/Closed/CourageAndGifts.lean')

edit('IV','命題71','IV.71',
r'''\begin{gathered}
\Gamma_{71}\to\mathrm{Friendship}(h,k)
 \land\mathrm{Grateful}(h,k)\land\mathrm{Grateful}(k,h)
 \land\mathrm{MaxGratitude}(h,k)\\[-.25em]
 {}\land\forall p,q\,[\mathrm{Comparable}(p,q)\land\mathrm{MaxGratitude}(p,q)
            \to(\mathrm{Free}(p)\land\mathrm{Free}(q))].
\end{gathered}''',
'命題35とその系1で目的を同じくする面での一致と有用性を確認し、命題37をそれぞれに適用して相手の善を欲する二方向を得る。感情定義34に対応させるため、相手が恩恵を与えたという認識と互いの友愛も区別する。最大の感謝が成立することと、自由でない組はそこに並ばないことは別であり、後者には比較範囲内に反例となるより上位の組があるという条件が要る。 自由な者の間に最も有用な協力が成立することから、自由でない者は同等に強い感謝を示せないとは従わない。自由な相手に返す行為の価値と、観察される感謝の強さは別であり、「自由な者だけ」に至るには同程度に達する場合を排除する条件が要る。 共通モデルには恩恵と理性的な働きの例があるが、人間が一人なので、二人の自由な者の相互の感謝は検査できない。',
r'''\begin{gathered}
\inferrule{\text{命題35・系1、命題37と}\ \color{added}\text{互いへの配慮と有用性から友愛へ}}
 {\text{同じ面での一致と有用性}\quad\text{相手の善を互いに望む}}
 {\mathrm{Friendship}(h,k)}\\[.45em]
\inferrule{\text{感情定義34と}\ \color{added}\text{同じ恩人への感謝}}
 {\text{同じ相手の善を求め、その相手を恩人と知る}}
 {\mathrm{Grateful}(h,k)\land\mathrm{Grateful}(k,h)}\\[.45em]
\inferrule{\color{added}\text{比較範囲内の最大性と、自由でない組の排除}}
 {\text{当の組の相互の感謝}\quad\text{比較できる他の組}}
 {\mathrm{MaxGratitude}(h,k)\quad
  \text{最大の比較対象は両者が自由}}
\end{gathered}''','ThroughIVAgency.IV71','Ethica/Closed/FriendshipAndFidelity.lean')

edit('IV','命題72','IV.72',
r'''\Gamma_{72}(h,e,k,g,i,o,a,b,w,n)\to
 [\neg\mathrm{BadFaith}(h,e,o)\land\mathrm{GoodFaith}(h,e,o)].''',
'同じ十全な観念に由来する行いを命題24により徳と結び、命題31の系で同じ面における実質的な一致が善であることを確認する。欺くことが徳なら万人に勧められるという一般化、万人がそれをするなら合意は言葉だけになるという移行、その言葉だけの合意が当の面での対立となることを分けた。実質的な合意がある場合にその行為の欺きを退けるが、危機一般であらゆる選択を決める定理ではない。 ある条件のもとで一つの行為が合理的であることと、すべての人・状況に同じ行為を勧めることは別である。仮定した一場面の行為から、一般的な協力の基礎が失われるという背理法に進むには、状況と一般化の範囲をつなぐ前提が要る。 共通モデルで観念の真と当人の理性的な行為を確かめたが、旧来の一致の接続条件は満たさない。観念の真理と合意を守る実践とを同じものと扱わない。',
r'''\begin{gathered}
\inferrule{\text{命題24と}\ \color{added}\text{欺きの徳を万人に一般化する}}
 {\text{同じ理性的な行い}\quad[\mathrm{BadFaith}(h,e,o)]^1}
 {\mathrm{UniversalBadFaith}(o)}\\[.45em]
\inferrule{\text{命題31の系と}\ \color{added}\text{口先だけの合意と実質的な対立}}
 {\mathrm{UniversalBadFaith}(o)\quad\text{当の面で実質的に一致する}}
 {\bot}\\[.45em]
\inferrule{\neg\text{導入 }(1)\text{ と}\ \color{added}\text{共有した非欺瞞の行為を誠実とする}}
 {\text{矛盾と同じ合意}}
 {\neg\mathrm{BadFaith}(h,e,o)\land\mathrm{GoodFaith}(h,e,o)}
\end{gathered}''','ThroughIVAgency.IV72','Ethica/Closed/FriendshipAndFidelity.lean')

edit('IV','命題73','IV.73',
r'''\begin{gathered}
\Gamma_{73}\to
 \mathrm{RationalParticipation}(c,h,e)
 \land\neg\mathrm{MovedByFear}_t(h,f,a)\\[-.25em]
 {}\land\mathcal{R}(s,h)\subsetneq\mathcal{R}(c,h).
\end{gathered}''',
'命題37を用いて、理性に従う人が自分に求めるものと同じ善を相手にも求める。そこから実質のある共通の合意に理性で従うことと、命題63によって当の恐れがその行為を導くのではないことを区別する。孤立時の選択肢が保たれることと、共同行為で初めて可能な選択肢があることを、同一の人について別々に確認する。全ての国家で自由が増すことや、その選択肢が実際に行使されることは言っていない。 共通モデルに外的な手段と理性的な能動があっても、他者の支えを数えたことで実行可能な状態が一つ増えたとは限らない。共同体の中での選択肢の増加を確認するには、その選択肢自体が必要である。',
r'''\begin{gathered}
\inferrule{\text{命題37と}\ \color{added}\text{他者の善と実質のある合意から理性的な参加へ}}
 {\text{同じ相手の善を求め、共通の取り決めが当の人に適用される}}
 {\mathrm{RationalParticipation}(c,h,e)}\\[.45em]
\inferrule{\text{命題63と}\ \color{added}\text{理性的な参加を恐れに基礎づけない}}
 {\text{当の恐れはその人の悲しみ}}
 {\neg\mathrm{MovedByFear}_t(h,f,a)}\\[.45em]
\inferrule{\color{added}\text{孤立での選択肢の保持と共同行為による新しい選択肢}}
 {\mathrm{RationalParticipation}(c,h,e)\quad\text{同じ人を比較する}}
 {\mathcal{R}(s,h)\subsetneq\mathcal{R}(c,h)}
\end{gathered}''','ThroughIIIEmbodied.IV73','Ethica/Closed/FreedomWithOthers.lean')

edit('IV','命題73の備考（訳）','IV.73s',
r'''\begin{gathered}
\Gamma_{73s}\to\mathrm{WantsOther}(h,k,x)\land
  \mathrm{AvoidsReciprocalHatred}_t(h,k)\land\mathrm{StrivesGenerously}_t(h,k).
\end{gathered}''',
'備考のうち、相手にも同じ善を望むことと、同じ敵意に憎しみで報いないよう努めることを、現行命題37と46で確かめる。寛大な応答が可能な場合の意図を扱い、相手の憎しみが実際に消えることは示さない。剛毅に関する備考の残りや、神の本性からの必然性を用いる解釈は、この定理の範囲外である。',
r'''\inferrule{\text{命題37と命題46}}
 {\text{同じ相手にも善を望む理性的努力}
 \quad\text{敵意に対して寛大な応答ができる}}
 {\begin{gathered}\mathrm{WantsOther}(h,k,x)\land\mathrm{AvoidsReciprocalHatred}_t(h,k)\\
 {}\land\mathrm{StrivesGenerously}_t(h,k)\end{gathered}}''','ThroughIIIEmbodied.IV73s','Ethica/Closed/FreedomWithOthers.lean')

edit('V','命題1','V.1',
r'''\begin{gathered}
\Gamma_{V1}(h,b,x,y,i,j,o)\to\mathrm{DirectBody}(h,b)\\[-.25em]
{}\land(\mathrm{ThoughtOrder}(h,i,j)\leftrightarrow\mathrm{BodilyOrder}(b,x,y))\\[-.25em]
{}\land\neg\mathrm{BodyDeterminesThought}(b,i)
 \land\neg\mathrm{ThoughtDeterminesBody}(i,b,o).
\end{gathered}''',
'第二部命題7のタグ付きの形を使い、同じ身体の二つの変状と、その対象をそれぞれ表す二つの観念を照合する。身体内・精神内の各連結を、その対象の因果・観念の連結とみなす条件は明示する。第三部命題2を通じて第二部命題6を使い、対応が属性をまたぐ因果ではないことを確認する。第二部命題18の記憶・連想の経路はこの定理で再現せず、この対応を恣意的な連想のすべてに広げない。 両方の系列の順序を同じ対応で比べれば、一方の順序を他方で読み戻せる。これは精神の操作が身体の操作を作用因として外から生じさせることを意味しない。 共通モデルでは、存在を対象とする実際の因果辺と対応する観念の連結を確認した。ただし先行する観念を本人が知覚せず、異なる身体作用に同じ知覚の観念が対応する。この事例はそのままでは、本人の二つの思考の順序を与えない。 第二の人についても、身体の存在に関する因果、対応する観念の形式的な因果、当の変状の知覚を、同じ記録上で区別して得た。本人は後の観念を知覚するが、先行する身体の現実存在を表す観念は知覚しない。身体の本質の観念を知覚する条件を加えても、この二つの観念は別である。したがって当の人物がこの二つの観念を考える順序までは示さない。',
r'''\begin{gathered}
\inferrule{\text{第二部命題7と}\ \color{added}\text{同じ身体と精神に範囲を固定する}}
 {\operatorname{obj}(i)=\operatorname{ex}(x)\quad
  \operatorname{obj}(j)=\operatorname{ex}(y)}
 {\mathrm{ThoughtOrder}(h,i,j)\leftrightarrow\mathrm{BodilyOrder}(b,x,y)}\\[.45em]
\inferrule{\text{第三部命題2（第二部命題6）}}
 {\text{同じ身体と観念が現実にある}}
 {\text{身体と観念は相互に因果的に決定しない}}
\end{gathered}''','ThroughII.V01','Ethica/Closed/AffectOrderAndDetachment.lean')

edit('V','命題2','V.2',
r'''\begin{gathered}
\Gamma_{V2}(h,s,e,i,u,t)\to u\preceq t\land u\ne t
 \land\mathrm{Attributed}_u(h,s,e)\land\mathrm{Rejoined}_t(h,e,i)\\[-.25em]
 {}\land\neg\mathrm{Love}_t(h,s,e)\land\neg\mathrm{Hate}_t(h,s,e)
 \land\neg\mathrm{DependentVacillation}_t(h,s,e).
\end{gathered}''',
'感情定義6・7では、ただ喜びや悲しみを覚えるだけでなく、外因としてその相手の観念が伴うことが愛・憎しみの条件である。当の感情が同じ外因に帰されなくなり、別の思考と結ばれた時点では、それに向けられたこの愛憎と、その愛憎に依存する動揺が成立しない。以前の帰属があったこと、喜びや悲しみの感情そのもの、別の感情から続く同じ相手への愛憎は消したことにしない。 別経路では、外因への帰属が記録として残ることと、それにいま注意を向けることを区別する。同じ喜びと帰属が残りながら、別の思考と結び、旧外因を考えることに依存する動揺だけが止まる事例を検証した。',
r'''\begin{gathered}
\inferrule{\text{感情定義6・7と否定導入}}
 {\neg\mathrm{Attributed}_t(h,s,e)}
 {\neg\mathrm{Love}_t(h,s,e)\land\neg\mathrm{Hate}_t(h,s,e)}\\[.45em]
\inferrule{\color{added}\text{動揺がこの愛憎に依存する}}
 {\neg\mathrm{Love}_t(h,s,e)\land\neg\mathrm{Hate}_t(h,s,e)}
 {\neg\mathrm{DependentVacillation}_t(h,s,e)}
\end{gathered}''','ThroughIIIEmbodied.V02','Ethica/Closed/AffectOrderAndDetachment.lean')

edit('V','命題3','V.3',
r'''\Gamma_{V3}(h,e,i,j)\to\mathrm{Acts}(h,e)\land\neg\mathrm{Suffers}(h,e).''',
'感情を精神だけに関係づけた面を扱う。当の感情を正確に捉えた観念が、当の結果の因果的な説明に入ることを補う。別の結果を説明する十全な観念を得ただけでは足りない。第二部命題21備考の「考察上の区別」を観念同士の数的同一性とは読まない。原文が引く第三部命題3に対応する分類には、第三部命題1を直接用いる。以前の受動を同時に仮定した証明ではなく、新しい説明における分類を示す。 同じ精神の受動を残すなら、その同じ結果を、そこで知覚される別の十全な観念が原因として説明することはできない。共通モデルでは、もとの受動と、十全な観念から生じる別の能動をともに確認した。その能動が受動の強さを抑えるのは、両者を結びつける条件を明示した場合である。同じ観念と作用を保ったまま、その条件を外すと強さは下がらない。',
r'''\inferrule{\text{第三部命題1と能動・受動の排他性}}
 {\inferrule{\color{added}\text{同じ感情を十全な観念によって説明する}}
  {\text{当の感情の混乱した観念}\quad\text{同じ精神の面を捉える十全な観念}}
  {\text{同じ結果がこの十全な観念を通じて生じる}}}
 {\mathrm{Acts}(h,e)\land\neg\mathrm{Suffers}(h,e)}''','ThroughIIIAgency.V03','Ethica/Closed/AffectOrderAndDetachment.lean')

edit('V','命題3の系','V.3c',
r'''\mathrm{Matched}_{s,t}(h,e)\land\mathrm{KnownMore}_{s,t}(h,e)
 \to\mathrm{GovernedMore}_{s,t}(h,e)\land\mathrm{PassiveLess}_{s,t}(h,e).''',
'命題3は能動か受動かの区別を与えるが、それだけでは受動の程度を比較できない。当の人・感情・側面を揃え、知り方と支配の比較、支配と受動の比較をそれぞれ明示する。数値尺度や比例関係は仮定しない。',
r'''\inferrule{\color{added}\text{支配が増せば受動は減る}}
 {\inferrule{\color{added}\text{よりよく知れば支配が増す}}
  {\mathrm{Matched}_{s,t}(h,e)\quad\mathrm{KnownMore}_{s,t}(h,e)}
  {\mathrm{GovernedMore}_{s,t}(h,e)}}
 {\mathrm{GovernedMore}_{s,t}(h,e)\land\mathrm{PassiveLess}_{s,t}(h,e)}''','ThroughIIIAgency.V03c','Ethica/Closed/AffectOrderAndDetachment.lean')

edit('V','命題4','V.4',
r'''\Gamma_{V4}(g,h,b,j,o)\to\exists a,q\,[
 \mathrm{Common}(a)\land\mathrm{Aspect}(q,b,o,a)\land
 \mathrm{Perceives}(h,q)\land\mathrm{Adequate}(q)].''',
'第二部命題12で、自分の身体の当の変状を表す観念が知覚されることを得る。補助定理2に基づく第二部命題38で、共通の性質を捉える観念の十全性を得る。この二つをつなぐには、当の変状のうちに、その共通の性質を捉えられることが要る。十全なのはその側面の観念であり、個別の変状全体を明晰判明に理解できるとはしない。 選んだ変状に限る別経路では、共通の性質がその変状の共同の原因に現れる条件を使い、第二部命題16と38の射影からその側面を得る。共通モデルでは同じ身体の二つの作用について、もとの知覚とは別の十全な観念が得られた。',
r'''\inferrule{\text{第二部命題38（補助定理2）と存在導入}}
 {\inferrule{\color{added}\text{当の変状のうちに共通の性質を捉える}}
  {\text{第二部命題12：同じ身体の当の変状を知覚}\quad\mathrm{Common}(a)}
  {\mathrm{Aspect}(q,b,o,a)\land\mathrm{Perceives}(h,q)}}
 {\begin{gathered}\exists a,q\,[\mathrm{Common}(a)\land\mathrm{Aspect}(q,b,o,a)\\[-.25em]{}\land\mathrm{Perceives}(h,q)\land\mathrm{Adequate}(q)]\end{gathered}}''','ThroughIIConstitution.V04','Ethica/Closed/AffectOrderAndDetachment.lean')

edit('V','命題4の系','V.4c',
r'''\begin{gathered}
\Gamma_{V4}\land\mathrm{Affect}(b,e,i,t,u)\land\mathrm{Represents}(i,b,o)\\
 \to\exists a,q\,[\mathrm{Common}(a)\land\mathrm{Aspect}(q,b,o,a)\\[-.25em]{}
 \land\mathrm{Involves}(i,q)\land\mathrm{Perceives}(h,q)\land\mathrm{Adequate}(q)].
\end{gathered}''',
'感情の観念と命題4の変状が同じ変状を指す場合を扱う。その変状の十全な側面を感情の観念も含むことを明示する。感情を伴う観念がそれ自体ですべて十全だという主張ではない。',
r'''\inferrule{\color{added}\text{同じ変状の側面を感情の観念にも保持する}}
 {\text{本部命題4：当の変状の十全な側面 }q\quad
  \text{感情の観念 }i\text{ は同じ変状を表す}}
 {\mathrm{Involves}(i,q)\land\mathrm{Adequate}(q)}''','ThroughIIConstitution.V04c','Ethica/Closed/AffectOrderAndDetachment.lean')

edit('V','命題5','V.5',
r'''\begin{gathered}
\Gamma_{V5}(h,b,e,x,o,i,t,k,a,n,p,c)\to
 k\in\{\mathrm{Joy},\mathrm{Sadness}\}\land \mathrm{Stronger}_t(h,i;a,n)\\[-.2em]
 {}\land\mathrm{Stronger}_t(h,i;a,p)\land \mathrm{Stronger}_t(h,i;a,c).
\end{gathered}''',
'「単純に想像する」とは、対象が自ら決めたように見え、その行為を決めた原因を知らない場合である。対象に実際に自由な意志があるという主張ではない。第三部命題49で同じ愛憎の帰属を比較し、第四部命題11で必然と見なす場合を可能・偶然と見なす場合と比べる。両命題の比較対象を揃える補完を明示した。原文の「他の条件が等しければ」の下で、この三種に対する優越を示す。 共通モデルでは同じ喜び、身体作用、観念を固定し、原因を問わない場合と、必然・可能・偶然として捉える場合を比較した。差の大きさを与える値はモデルの設定であり、対象の自由意志を実在させる条件ではない。',
r'''\begin{gathered}
\inferrule{\text{第三部命題49と}\ \color{added}\text{帰属比較を同じ像の感情強度につなぐ}}
 {\begin{gathered}\color{added}\text{原因を知らない単純な像は自由だと見なす}
  \\ \color{added}\text{必然と見なす像を決定された帰属に対応させる}\end{gathered}}
 {\mathrm{Stronger}_t(h,i;a,n)}\\[.5em]
\inferrule{\text{第四部命題11}}
 {\begin{gathered}\color{added}\text{可能と見なす像は非必然の比較に入る}
  \\ \color{added}\text{偶然と見なす像は非必然の比較に入る}\end{gathered}}
 {\mathrm{Stronger}_t(h,i;n,p)\land\mathrm{Stronger}_t(h,i;n,c)}\\[.5em]
\inferrule{\text{比較の推移}}
 {\mathrm{Stronger}_t(h,i;a,n)\quad
 \mathrm{Stronger}_t(h,i;n,p)\quad\mathrm{Stronger}_t(h,i;n,c)}
 {\mathrm{Stronger}_t(h,i;a,p)\land\mathrm{Stronger}_t(h,i;a,c)}
\end{gathered}''','ThroughIIIEmbodied.V05','Ethica/Closed/CausalUnderstandingOfAffects.lean')

edit('V','命題6','V.6',
r'''\begin{gathered}
\Gamma_{V6}(h,e,x,t,k,w,n)\to\mathrm{Felt}_t(h,x,k)\\[-.2em]
 {}\land\mathrm{Toward}_t(h,e,x;q_{\mathrm{traced}})
     <\mathrm{Toward}_t(h,e,x;q_{\mathrm{initial}})
 \land\mathrm{LessPassive}_t(h,e,x).
\end{gathered}''',
'対象を同じ因果の秩序のもとで捉え、その有限な状態に先行する原因の連鎖を第一部命題28・29から得る。因果連鎖があるだけでは精神がそれを理解するとは限らず、理解するだけで当の感情が弱まるとも限らない。そこで、当の対象の理解が当の感情をその対象に帰す度合いを下げるときに限り、第三部命題48の順序比較で対象への感情が弱まることを示す。受動性の減少には別の接続を置く。原文の第五部命題5に即した比較を経る代わりに、帰属の変化を直接明記した再構成である。 共通モデルでは、当の対象に至る因果連鎖が実際に構成できても、それを想像する本人の観念に外的原因の説明が揃わない。因果連鎖は、理解や受動性の減少を直接には与えない。',
r'''\begin{gathered}
\inferrule{\color{added}\text{同じ対象の原因を理解して帰属が弱まる}}
 {\begin{gathered}\text{第一部命題28：有限状態の因果連鎖}\\ \text{第一部命題29：同じ秩序での決定}\end{gathered}}
 {q_{\mathrm{traced}}<q_{\mathrm{initial}}}\\[.5em]
\inferrule{\text{第三部命題48と}\ \color{added}\text{帰属の弱まりと受動の減少を結ぶ}}
 {q_{\mathrm{traced}}<q_{\mathrm{initial}}\quad\mathrm{Felt}_t(h,x,k)}
 {\begin{gathered}
 \mathrm{Felt}_t(h,x,k)\land\mathrm{LessPassive}_t(h,e,x)\\
 {}\land\mathrm{Toward}_t(h,e,x;q_{\mathrm{traced}})
 <\mathrm{Toward}_t(h,e,x;q_{\mathrm{initial}})
 \end{gathered}}
\end{gathered}''','ThroughIIIEmbodied.V06','Ethica/Closed/CausalUnderstandingOfAffects.lean')

edit('V','命題7','V.7',
r'''\begin{gathered}
\Gamma_{V7}\to \mathrm{BlocksPresence}_t(h,e)\land \exists u\,
 [\,t\prec u\land\neg\Delta_{t,u}(h,p)\\[-.2em]
 {}\land\Delta_{t,u}(h,q)\land\neg\mathrm{Contrary}_u(h,p,q)\,].
\end{gathered}''',
'第二部命題17で、対象を現前するものとして表すことを妨げる身体変状を確かめる。第二部命題38で、理性的な感情に関わる共通の性質の観念の十全性を確かめる。十全性だけから時間的な安定は従わない。外部から支えられない当の対立に絞り、理性的な応答の安定を明示して第五部公理1を適用する。この定理でいう優位とは、その対立が終わるときに変化するのが相手側だということであり、数値的な強度比較、あらゆる場面への一般化、後者の消滅は示さない。第四部命題6・9の経路は直接には使わない。 共通モデルでは、思い出した対象は現在に存在しないが、現前するかのように表される。その不在だけでは、この証明が要する「現前として表すことが妨げられる」は出ない。',
r'''\begin{gathered}
\inferrule{\text{第二部命題17・背理法}}
 {\text{当の像は対象を現前するものとして表さない}}
 {\mathrm{BlocksPresence}_t(h,e)}\\[.5em]
\inferrule{\color{added}\text{当の対立では理性的な側が安定}}
 {\begin{gathered}
 \text{第二部命題38・}\color{added}\text{理性的感情と共通の観念をつなぐ}\\
 \color{added}\text{同じ対象の現前を妨げ、当の感情は外から支えられない}
 \end{gathered}}
 {\forall u\,(t\prec u\to\neg\Delta_{t,u}(h,p))}\\[.5em]
\inferrule{\text{第五部公理1と選言の除去}}
 {\mathrm{Contrary}_t(h,p,q)\quad\text{理性的な }p\text{ は変化しない}}
 {\exists u\,[\,t\prec u\land\Delta_{t,u}(h,q)\land\neg\mathrm{Contrary}_u(h,p,q)\,]}
\end{gathered}''','ThroughIIIEmbodied.V07','Ethica/Closed/CausalUnderstandingOfAffects.lean')

edit('V','命題8','V.8',
r'''\Gamma_{V8}(e,f,o,S,T,c)\to\mathrm{JointPowerGrows}_o(S,T)\land\mathrm{Stronger}_o(f,e).''',
'第三部命題7は各有限な原因の現実的本質と自己保存の働きの一致を示すが、原因を増やせば合力が必ず増すとはいわない。もとの原因を保ったまま新しい原因が同じ面に加わり、共同作用の力が増す場合を区別する。その増加がその面での感情の強さに反映される条件も示す。第四部命題5は受動への外因の寄与を扱うが、この厳密な増加はそのままでは出ない。原因の数だけで大小を決めず、足し算も仮定しない。 共通モデルでは、同じ身体作用に有限な二つの原因が寄与することを確認した。二つの原因があるという事実からは、それらが同じ面の合力を増すことも、そこからある喜びが強まることも出ない。',
r'''\begin{gathered}
\inferrule{\color{added}\text{同じ面の共同作用を増す有効な追加}}
 {\text{第三部命題7：各有限原因の働き}\quad S\subseteq T\quad c\in T\setminus S}
 {\mathrm{JointPowerGrows}_o(S,T)}\\[.5em]
\inferrule{\color{added}\text{共同作用の増加をその感情の比較へ移す}}
 {\mathrm{JointPowerGrows}_o(S,T)\quad\text{同じ説明の面 }o}
 {\mathrm{Stronger}_o(f,e)}
\end{gathered}''','ThroughIIIEmbodied.V08','Ethica/Closed/CausalUnderstandingOfAffects.lean')

edit('V','命題9','V.9',
r'''\begin{gathered}
\Gamma_{V9}(h,b,n,t,k)\to\mathrm{LessHarm}_t(h,b,n)\land\mathrm{LessPassive}_t(h,b,n)\\[-.2em]
 {}\land\forall e\,(\mathrm{MatchedCause}_t(h,e,b,n)\to
 \mathrm{Toward}_t(h,e,b;q_b)<\mathrm{Toward}_t(h,e,n;q_n)).
\end{gathered}''',
'同じ大きさの二つの感情を比較する。思考が一つの対象に拘束される度合いと、有害さ・受動性への影響は、それぞれ区別する。第四部命題26・27の考え方に沿うが、それらの命題だけでは二つの感情の害の大小は決まらない。また、原因の数が増えても、どの原因への帰属も弱まるとは限らない。第三部命題48の強度比較は、個々の原因について帰属が下がり、その比較をもう一方の感情にも移せる場合に適用する。平均値の低下から各原因への感情の低下を結論しない。 別経路では、同じ人の同じ喜びの総量を4に固定し、同じ原因への帰属を4から2に下げ、残り2を新たに考える原因へ配分した。数は検査用のモデル値である。思考の拘束、害、受動性がこの比較で一緒に減るのは、補完として置いた関係の範囲に限る。',
r'''\begin{gathered}
\inferrule{\color{added}\text{広く考えられることと拘束の緩和を結ぶ}}
 {\text{同じ大きさ}\quad\text{多くの原因を一緒に考える}}
 {\mathrm{LessRestriction}_t(h,b,n)}\\[.4em]
\inferrule{\text{第三部命題7・連言導入}}
 {\begin{gathered}
 \color{added}\text{思考の拘束の弱まりを害に反映する}\\
 \color{added}\text{思考の拘束の弱まりを受動に反映する}
 \end{gathered}}
 {\mathrm{LessHarm}_t(h,b,n)\land\mathrm{LessPassive}_t(h,b,n)}\\[.4em]
\inferrule{\text{第三部命題48}}
 {\begin{gathered}
 \color{added}\text{照合した各原因への帰属が弱まる}\\
 \color{added}\text{もう一方の感情に比較の基準を対応させる}
 \end{gathered}}
 {\mathrm{Toward}_t(h,e,b;q_b)<\mathrm{Toward}_t(h,e,n;q_n)}
\end{gathered}''','ThroughIIIEmbodied.V09','Ethica/Closed/CausalUnderstandingOfAffects.lean')

edit('V','命題10','V.10',
r'''\begin{gathered}
\Gamma_{V10}(h,b,x,y,i,j,o,t,ps)\to \mathrm{Adequate}(j)
 \land\mathrm{BodilyOrder}(b,x,y)\\[-.2em]
 {}\land\neg\mathrm{ThoughtDeterminesBody}(i,b,o).
\end{gathered}''',
'妨げがないことだけで明晰判明な観念を形成できるとは限らない。すでに使える足場があり、指定した観念から当の観念が従う場合に、第二部命題40で結論の十全性を得る。同じ精神におけるこの導出を観念の連結とみなす条件を置くと、第五部命題1で、その観念がそれぞれ表す同じ身体の二つの変状の連結が従う。意志や精神が身体を因果的に動かすとは結論しない。第四部命題26・27・30の障害の説明は原文の経路であり、この定理では障害がないことを入力にする。 当の反対の感情に妨げられていないことだけでは、必要な観念を形成し実際に別の観念を導く能力があるとは限らない。第五部命題1は既に成立した秩序の対応を与えるが、秩序を作る力が当の精神にあることは別の条件である。 共通モデルでは十全な観念から別の十全な観念を導き、当の人の理解への寄与を確認したが、同じ身体の二つの作用は知覚上同じ観念で表される。身体変状の配列替えはこの証拠からは出ない。',
r'''\begin{gathered}
\inferrule{\text{第二部命題40}}
 {\color{added}\text{妨げがなく指定した十全な観念を使える}
  \quad\text{当の観念導出}}
 {\mathrm{Adequate}(j)}\\[.5em]
\inferrule{\text{第五部命題1}}
 {\color{added}\text{同じ導出に観念の連結を対応させる}
  \quad\text{対象となる二つの変状}}
 {\mathrm{BodilyOrder}(b,x,y)\land\neg\mathrm{ThoughtDeterminesBody}(i,b,o)}
\end{gathered}''','ThroughIIConstitution.V10','Ethica/Closed/CausalUnderstandingOfAffects.lean')

edit('V','命題11','V.11',
r'''\begin{gathered}
\Gamma_{V11}\to \mathrm{RecallWindow}_d(t::L)\land |L|<|t::L|\\
 {}\land \mathrm{Stronger}_o(f,e)\land\mathrm{MoreOccupying}(h,f,e).
\end{gathered}''',
'多くの事物に結びつくことと、同じ像が実際に呼び戻される回数とは別である。新しい手掛かりが実際に働き、同じ観察範囲でまだ数えていない時点に同じ像を想い起こすとき、第二部命題18で一回増える。第五部命題8は同じ面での作用の力を比較するもので、回数を直接証明しない。回数の増加と力の増加が精神をより占めることへの接続も明示した。 共通モデルに思い出される喜びと実際の想起はあるが、対象108を再び想起する時点は一つに限られる。原因や手がかりを複数数えても想起の時点数は増えない。',
r'''\begin{gathered}
\inferrule{\text{第二部命題18と重複しない想起時点の追加}}
 {t\notin L\quad\text{手掛かりが実際に働き、妨げがない}}
 {\mathrm{RecallWindow}_d(t::L)\land |L|<|t::L|}\\[.4em]
\inferrule{\color{added}\text{想起と作用の増加を精神の占有に結ぶ}}
 {|L|<|t::L|\quad\text{第五部命題8：}\;\mathrm{Stronger}_o(f,e)}
 {\mathrm{MoreOccupying}(h,f,e)}
\end{gathered}''','ThroughIIIEmbodied.V11','Ethica/Closed/CausalUnderstandingOfAffects.lean')

edit('V','命題12','V.12',
r'''\begin{gathered}
\Gamma_{V12}\to \mathrm{LearnedTogether}(b,c,x)\land
 \exists u\,[\,\mathrm{Together}_u(h,x,c)\land\neg\mathrm{Together}_u(h,x,d)\,].
\end{gathered}''',
'明晰判明に理解された事物のうち、十全な前提から導く場合を第二部命題40で扱う。その理解と同じ手掛かりの想起を照合する。想起が増えても別の事物を同時に考えるとは限らないので、当の事物を一緒に考える機会と、その経験から結びつきができる条件を明示する。「より容易」は、この比較で通常の像にはない結びつきの機会が得られる範囲で示す。確率や学習速度の一般比較ではない。 ある観念が単独で何度も現れても、結びつけたい他の像と一緒に現れる機会が増えるとは限らない。第二部命題18を適用するには、同じ主体と時間に両方の像が現れる条件が必要である。 共通モデルで想起と十全な導出が両立しても、十全な結論の観念はその身体作用を表す当の観念ではない。想起の経路と十全な結論を同じ連合に数えない。',
r'''\begin{gathered}
\inferrule{\color{added}\text{十全な観念を同時に考える機会につなぐ}}
 {\text{第二部命題40：十全な帰結}\quad\text{第二部命題18：同じ手掛かりの想起}}
 {\exists u\,\mathrm{Together}_u(h,x,c)}\\[.4em]
\inferrule{\color{added}\text{同時に考える機会を身体の連合に結ぶ}}
 {\mathrm{Together}_u(h,x,c)\quad\neg\mathrm{Together}_u(h,x,d)}
 {\mathrm{LearnedTogether}(b,c,x)}
\end{gathered}''','ThroughIIConstitution.V12','Ethica/Closed/CausalUnderstandingOfAffects.lean')

edit('V','命題13','V.13',
r'''\Gamma_{V13}\to\mathrm{RecallWindow}_d(t::L)\land |L|<|t::L|.''',
'連合が増えることは手掛かりの候補が増えることであり、それだけでは実際の想起回数は増えない。第二部命題18により、新たな手掛かりが働き、妨げなく同じ像を想い起こすことを得る。以前の想起を保ち、同じ観察範囲にある重複しない時点を一つ加えて比較する。 共通モデルでは、対象108を時点一つで思い出し、記録を0件から1件に増やした。同じ対象については他に異なる想起時点がなく、手がかりを数え直して2件とはできない。',
r'''\inferrule{\text{第二部命題18・重複のない時点を追加}}
 {\text{新しい手掛かりを再現}\quad\text{学習済みの連合}\quad
  \text{妨げなし}\quad t\notin L}
 {\mathrm{RecallWindow}_d(t::L)\land |L|<|t::L|}''','ThroughIIConstitution.V13','Ethica/Closed/CausalUnderstandingOfAffects.lean')

edit('V','命題14','V.14',
r'''\begin{gathered}
\Gamma_{V14}(h,b,j)\to\exists g\,\bigl[\mathrm{God}(g)\land
 \forall o,e\,(\mathrm{Occurs}(b,o)\land\mathrm{Term}(b,o,e)\land E(e)\\
 \to\exists a,q\,[\mathrm{Aspect}(q,b,o,a)\land\mathrm{Perceives}(h,q)
 \land\mathrm{Adequate}(q)\land\mathrm{Refers}(h,o,q,g)])\bigr].
\end{gathered}''',
'第五部命題4で同じ身体の各変状の共通の側面を十全に捉える。第一部命題15は同じ神について対象が神を通して考えられることを与えるが、そのことと、その人が当の変状を神の観念に結びつけられることは別である。その接続を補うと、実在する対象を指定できる各変状について、一つの神を固定して結論を得る。個々の変状全体の十全性、すべての観念の同時の形成、数的に同じ一個の観念は主張しない。 身体変状の明晰な概念が可能であり、その対象が神に依存していても、精神がその当の変状を神の観念に結びつけられることまでは従わない。依存の事実と、その事実を認識する作用が実行可能であることを分ける。 選んだ変状に限る別経路で、同じ身体の二つの作用について、共通の性質の十全な観念と、各作用の有限な寄与者が神を通じて捉えられ神のうちにあることを確認した。前者の観念を持つだけで、人がその変状を神に関係づけて考えるとはいわない。',
r'''\inferrule{\color{added}\text{当の変状の観念を神へ関係づける}}
 {\begin{gathered}\text{第五部命題4：当の変状の十全な側面 }q\\
  \text{第一部命題15：その対象は同じ神を通して考えられる}\end{gathered}}
 {\mathrm{Refers}(h,o,q,g)}''','ThroughIIConstitution.V14','Ethica/Closed/CausalUnderstandingOfAffects.lean')

edit('V','命題15','V.15',
r'''\begin{gathered}
\Gamma_{V15}\to\exists g,x,y\,[\mathrm{God}(g)\land
 \mathrm{Love}_t(h,g,x)\land\mathrm{Love}_t(h,g,y)\\
 {}\land\mathrm{LoveStronger}_t(h,g,y,x)].
\end{gathered}''',
'同じ当人の二つの比較可能な自己観察について、第三部命題53が喜びとその比較を与える。第五部命題14は同じ神への関係を与えるが、単に神が観念に現れるだけではその喜びの原因と考えたことにはならない。当の喜びの原因を神として捉える条件の下で感情定義6を用いる。同じ原因への愛が喜びの増加とともに強まる条件も分けた。神の側が喜ぶことや、すべての自己理解が同じ一つの感情を強めることは主張しない。 神を原因として伴う喜びなら定義上神への愛に属するが、二つの段階の自己理解の差が愛の強さの差になるかは別である。理解が一層明晰になっても同じ強さの愛が続く場合は、これらの条件だけでは排除できない。 共通モデルでは、二つの身体作用に関わる刺激が108と120に分かれ、旧式のように同じ外的対象を二つの作用へ入れられない。第三部命題53と本命題の別経路では、同じ人・身体・時点の条件を保って、二つの作用にそれぞれの寄与者を割り当てられるようにした。また、神が内在因であることを、感情の向く外的手がかりだという記述に置き換えられない。',
r'''\begin{gathered}
\inferrule{\text{感情定義6と}\ \color{added}\text{同じ喜びの原因を神として捉える}}
 {\begin{gathered}\text{第三部命題53：自己の力を捉える喜び}\\
    \text{第五部命題14：当の変状を同じ神に関係づける}\end{gathered}}
 {\mathrm{Love}_t(h,g,x)\land\mathrm{Love}_t(h,g,y)}\\[.5em]
\inferrule{\color{added}\text{同じ原因への喜びの比較を愛の比較に移す}}
 {\text{第三部命題53：喜びの比較}\quad\text{原因としての同じ }g}
 {\mathrm{LoveStronger}_t(h,g,y,x)}
\end{gathered}''','ThroughIIIEmbodied.V15','Ethica/Closed/CausalUnderstandingOfAffects.lean')

edit('V','命題16','V.16',
r'''\begin{gathered}
\Gamma_{V16}\to\exists g\,[\mathrm{God}(g)\land
 \forall Q,r\,(\mathrm{Eligible}_Q(r)\to C_W(r)\le C_W(\ell)\\[-.2em]
 {}\land F_W(r)\le F_W(\ell)\land\mathrm{OccupiesAtLeast}_Q(\ell,r))].
\end{gathered}''',
'同じ観察範囲の各比較相手を扱う。相手の想起時点に、第五部命題14で同じ神に関係づけられる身体変状と自己理解の喜びがある場合、命題15の定義に沿って神への愛を得る。その機会がこの愛を支え、同じ時点で愛への寄与が相手に劣らないという二条件を分けると、想起回数と寄与の和の両方で劣らない。精神の占有についても別の対応が要る。有限の共通範囲と条件を満たす相手の比較であり、同率を排除せず、無条件の最大性は示さない。 多くの変状が同じ愛を呼び起こしても、他の感情より精神を長く、強く占めるとは限らない。結合する変状の数や想起の機会と、精神の中で比較する占有の程度は別である。 共通モデルでは同じ喜びについて注意の配分による違いを確認した。しかし神を外的な手がかりとして帰属させる経路はなく、神への愛が他の感情より占有するという比較ではない。',
r'''\begin{gathered}
\inferrule{\text{命題14と命題15の喜びの経路}}
 {\color{added}\text{相手の各想起時点を当の変状と喜びに結ぶ}}
 {\text{その機会に神を原因と考える喜び}}\\[.4em]
\inferrule{\text{有限和の単調性}}
 {\begin{gathered}\color{added}\text{その機会が同じ愛を支える}\\
 \color{added}\text{同じ時点で愛への寄与は劣らない}\end{gathered}}
 {C_W(r)\le C_W(\ell)\land F_W(r)\le F_W(\ell)}\\[.4em]
\inferrule{\color{added}\text{両方の比較を精神の占有へ移す}}
 {C_W(r)\le C_W(\ell)\land F_W(r)\le F_W(\ell)}
 {\mathrm{OccupiesAtLeast}_Q(\ell,r)}
\end{gathered}''','ThroughIIIEmbodied.V16','Ethica/Closed/CausalUnderstandingOfAffects.lean')

edit('V','命題17','V.17',
r'''\begin{gathered}
\Gamma_{V17}(g)\to(\forall e\,\neg\mathrm{Suffers}(g,e))\\[-.2em]
 {}\land(\forall e,t\, [\neg\mathrm{Joy}_t(g,e)\land\neg\mathrm{Sadness}_t(g,e)]).
\end{gathered}''',
'受動の排除と喜び・悲しみの排除は別の論証である。受動が神の側に不十全な観念を要するとし、第二部命題32でその観念が真であることを得る。真と十全をこの範囲でつなぐ条件は明示する。喜びと悲しみのような移行が、神の同じ属性の現れに差を生じるとするなら、第一部命題20の系2の不変性に反する。人間の側に現れる感情や永遠な知的愛とは区別する。 神がより完全にも不完全にもならないなら、移行としての喜び・悲しみは生じない。他方、すべての観念が真であることを、すべてが十全であることへ移すには第二部定義4の内的性質を満たすと示す必要がある。真という条件だけにはその向きがない。 共通モデルの観念8は真だが、人間の当の知覚としては不十全であり、真から十全へ無条件に移す補完は成立しない。一方、このモデルの神には受動と喜び・悲しみを認めないことを、有限な人間とは異なる因果と感情の範囲を使って直接確かめた。 二人の拡張例にも同じ因果の規則を適用した。神に帰す限り十分な原因であることと、有限な人間に受動や身体の変化があることは両立する。第一の人の知的愛も同じ記録に残り、神が喜びや悲しみを受けるという意味ではない。第二の人の自己認識と身体の認識を加えても、神の非受動性も、第一の人の受動と第二の人の身体の変化も保たれる。',
r'''\begin{gathered}
\inferrule{\text{第二部命題32と矛盾}}
 {\color{added}\text{受動にはこの範囲の不十全な観念が要る}
   \quad\color{added}\text{完全な神の範囲で真と十全を結ぶ}}
 {\forall e\,\neg\mathrm{Suffers}(g,e)}\\[.5em]
\inferrule{\text{第一部命題20の系2と矛盾}}
 {\color{added}\text{喜び・悲しみには神の属性の現れの変化が要る}}
 {\forall e,t\, [\neg\mathrm{Joy}_t(g,e)\land\neg\mathrm{Sadness}_t(g,e)]}
\end{gathered}''','ThroughIIIEmbodied.V17','Ethica/Closed/CausalUnderstandingOfAffects.lean')

edit('V','命題17の系','V.17c',
r'''\Gamma_{V17}(g)\to\forall x,e,t\, [\neg\mathrm{Love}_t(g,x,e)\land\neg\mathrm{Hate}_t(g,x,e)].''',
'感情定義6・7の意味で愛と憎しみを捉える。神の側に喜びも悲しみもないことを命題17から受け取り、当の相手に向けられたこの意味での愛と憎しみを排除する。永遠な知的愛を同じ定義に押し込めない。',
r'''\inferrule{\text{第五部命題17・感情定義6と7}}
 {\neg\mathrm{Joy}_t(g,e)\quad\neg\mathrm{Sadness}_t(g,e)}
 {\neg\mathrm{Love}_t(g,x,e)\land\neg\mathrm{Hate}_t(g,x,e)}''','ThroughIIIEmbodied.V17c','Ethica/Closed/CausalUnderstandingOfAffects.lean')

edit('V','命題18','V.18',
r'''\Gamma_{V18}(h,g,t)\to\forall e\,(\mathrm{AdequatelyRegards}(h,g,e,t)\to
 \neg\mathrm{Hate}_t(h,g,e)).''',
'第二部命題47（命題46を使用）で、神の本質についての十全な観念を得る。その観念を持つことと、仮定した憎しみのこの結果がまさにその観念から生じることは別である。接続を置いた同じ結果について第三部命題1で能動と判定し、第三部命題59で悲しみの分類を排除する。ここで否定するのは神を十全に捉えるかぎりでの神への憎しみであり、別の結果としての悲しみや、不十全に考えた神についての感情まで除かない。 当の十全な観念が原因となる能動に悲しみは属さない。同じ神を名指す不明瞭な別の像による感情の可能性までは、この経路だけでは排除しない。ただし原文がその場合を本当に神への憎しみと認めるかは、対象の同定の問題である。 共通モデルでは、神の本質に関する十全な観念と、有限な人間の悲しみが同じ時点に成り立つ。この観念が原因として働く別の能動を得ても、この悲しみの原因をその観念に取り替えることはできない。',
r'''\begin{gathered}
\inferrule{\text{第三部命題1}}
 {\begin{gathered}\text{第二部命題46・47：神の本質の十全な観念}\\
 \color{added}\text{同じ結果がその十全な観念を通じて生じる}\end{gathered}}
 {\mathrm{Acts}(h,e)}\\[.4em]
\inferrule{\text{第三部命題59と感情定義7}}
 {\mathrm{Acts}(h,e)\quad
 \color{added}\text{当の悲しみを同じ結果に分類する}}
 {\neg\mathrm{Hate}_t(h,g,e)}
\end{gathered}''','ThroughIIIEmbodied.V18','Ethica/Closed/CausalUnderstandingOfAffects.lean')

edit('V','命題18の系','V.18c',
r'''\begin{gathered}\Gamma_{V18}(h,g,u)\land t\preceq u\land\mathrm{Love}_t(h,g,e)
 \land\mathrm{AdequatelyRegards}(h,g,e,u)\\[-.2em]{}\to t\preceq u\land \mathrm{Love}_t(h,g,e)\land\neg\mathrm{Hate}_u(h,g,e).\end{gathered}''',
'同じ人・神・感情を二時点で照合する。後の時点にも神を十全に捉える範囲が保たれているなら、命題18から当の感情は憎しみとしては成立しない。愛の事実を過去のものとして保ったまま述べる。時間が経っても認識の条件が常に維持されることや、別の感情が生じないことは示さない。',
r'''\inferrule{\text{第五部命題18を後の時点に適用}}
 {\text{同じ当人・神・感情}\quad\mathrm{AdequatelyRegards}(h,g,e,u)}
 {\neg\mathrm{Hate}_u(h,g,e)}''','ThroughIIIEmbodied.V18c','Ethica/Closed/CausalUnderstandingOfAffects.lean')

edit('V','命題19','V.19',
r'''\begin{gathered}
\Gamma_{V19}\land\mathrm{Love}_t(h,g,e)\to
 \bigl[\neg\exists y,u\,\mathrm{Love}_u(g,h,y)\bigr]\\[-.25em]
 {}\land\neg\mathrm{RationalReciprocity}_t(h,g).
\end{gathered}''',
'命題17の系から、同じ神が通常の感情の意味で愛を返すことはあり得ない。これだけでは、不可能なことを想像して求める人がいないとはいえない。対象をそのまま神として愛し、実現できる目的として相手からの通常の愛を求める場合に絞って、この企てが成り立たないことを示す。原文が第三部命題19・28で辿る、神でなくなることを求めれば悲しみを求めることになるという経路は直接用いない。 神から同じ種類の愛が返ることが不可能だとしても、人がそれを求めること自体が不可能とはいえない。相互愛を求める者が同じ神でなくなることや自分の悲しみを望むといえるには、願う内容が当の帰結をも含むことが必要である。 共通モデルでは、神の側に喜びが生じないので、感情定義6の意味で返ってくる愛はない。これは人間の喜びを否定せず、あらゆる願望や、後に論じる知的愛も対象としない。',
r'''\begin{gathered}
\inferrule{\text{第五部命題17の系}}
 {\mathrm{God}(g)}
 {\neg\exists y,u\,\mathrm{Love}_u(g,h,y)}\\[.45em]
\inferrule{\color{added}\text{同じ神から実現可能な返愛だけを目指す}}
 {\neg\exists y,u\,\mathrm{Love}_u(g,h,y)\quad\mathrm{Love}_t(h,g,e)}
 {\neg\mathrm{RationalReciprocity}_t(h,g)}
\end{gathered}''','ThroughIIIEmbodied.V19','Ethica/Closed/CausalUnderstandingOfAffects.lean')

edit('V','命題20','V.20',
r'''\begin{gathered}
\Gamma_{V20}\to\neg\mathrm{Envy}_t(h,k,g)\land\neg\mathrm{Jealous}_t(h,k,g)\\[-.2em]
 {}\land\mathrm{HoldsLove}_t(h,g)\land\mathrm{Stronger}_p(f,e).
\end{gathered}''',
'原文では最高善を共有でき、他者もそれを享受することを望む点を第四部命題28・36・37から得る。この再構成では、同じ善を非競合的に共有し、相手の享受を望むことを比較の条件にする。妬みと嫉妬については、その二条件との衝突を別々に示す。第三部命題31で同じ対象を喜ぶ相手の像が実際の支えを作る場合を得て、第五部命題8で当の愛が強まると示す。参加者の人数だけで愛の強さを決めず、別の対象への妬みや嫉妬は否定しない。 同じ善の共有を想像することで愛が強まることと、一人増すごとに愛が必ず強まることを分ける。他者が愛していると一度認めれば支えが生じ、それ以上は同じ強さを保つ場合でも、第三部命題31の比較は成り立つ。 共通モデルにある外因への帰属だけでは、すでにある神への愛という入力を満たせない。また、旧式の像と身体変状を同一視する条件はこのモデルに適用できない。「共有されている認識」と「他者の喜びにより強められた同じ愛」を区別する。',
r'''\begin{gathered}
\inferrule{\text{同じ善と同じ愛に関する否定導入}}
 {\begin{gathered}\color{added}\text{妬みは他者の享受を望むことと両立しない}\\
 \color{added}\text{この嫉妬には同じ愛をめぐる競合が要る}\end{gathered}}
 {\neg\mathrm{Envy}_t(h,k,g)\land\neg\mathrm{Jealous}_t(h,k,g)}\\[.5em]
\inferrule{\text{第五部命題8}}
 {\text{第三部命題31の新しい支え}\quad
  \color{added}\text{新しい支えを同じ愛の作用に結ぶ}}
 {\mathrm{Stronger}_p(f,e)}
\end{gathered}''','ThroughIIIEmbodied.V20','Ethica/Closed/CausalUnderstandingOfAffects.lean')

edit('V','命題21','V.21',
r'''\begin{gathered}
\Gamma_{V21}(h,g)\to\exists b\,[\mathrm{DirectBody}(h,b)\\[-.2em]{}
\land\forall e,t\,\bigl((e\ne b\land\mathrm{Imagines}_t(h,e)\to E_t(b)\land
 \exists i,s,o\,\mathrm{Hist}_{\le t}(h,b,e,i,s,o))\\
 {}\land(\mathrm{Imagines}_t(h,e)\to E_t(b))\land
 (\mathrm{Remembers}_t(h,e)\to E_t(b))\bigr)].
\end{gathered}''',
'思い浮かべる対象を実在するものとして表すことと、その対象が今実在することは別である。第二部命題26で、同じ身体に生じた以前の変状へのつながりを確認する。これとは別に、現在の想像や想起が現にある同じ身体の変状に支えられることを補う。したがって当の身体は想像・想起の時点に存続する。原文には第二部命題8の系を経る説明があるが、実装は本質の観念から時間的存続を導かず、現在の身体的な支えから存続を確かめる。 現実の身体変状と、同じ身体での痕跡の再現として想像と記憶を扱うなら、身体の持続が必要である。永遠の相で身体の本質を了解することは、後の記憶と同じ働きではない。 同じ二人の記録に時点を付けると、第一の人は存続する身体によって、もはやその時点に存在しない対象を思い出す。第二の人については早い時点に身体の変状と像の知覚を認めるが、同じ身体が実在しない後の時点には、この条件を満たす想像や想起はない。変状を識別する番号は時点を表さない。',
r'''\begin{gathered}
\inferrule{\text{第二部命題26：同じ身体の変状の履歴}}
 {\color{added}\text{想像には現在の身体的な支えが要る}}
 {\exists i,s,o\,\mathrm{Hist}_{\le t}(h,b,e,i,s,o)}\\[.5em]
\inferrule{\color{added}\text{当の支えには同じ身体の存続が要る}}
 {\begin{gathered}\text{想像、または想起}\\
 \color{added}\text{想起にも現在の身体的な支えが要る}\end{gathered}}
 {E_t(b)}
\end{gathered}''','ThroughIIConstitution.V21','Ethica/Closed/CausalUnderstandingOfAffects.lean')

edit('V','命題24','V.24',
r'''\begin{gathered}
\Gamma_{V24}(h,x,s,t)\to\exists g,a\,[\mathrm{God}(g)\land\mathrm{AttributeOf}(a,g)\\
 {}\land\mathrm{GraspsExpressionBetter}_{s,t}(h,x,a)
 \land\mathrm{UnderstandsGodBetter}_{s,t}(h,g)].
\end{gathered}''',
'第一部命題25の系によって、当の有限な個物が神の属性を一定の仕方で表すことを得る。その個物をよく理解することが当の表現の理解を深め、さらに神の理解を深めるという二つの接続を示す。個物の理解が増えたというだけで、どの面でも神をよく理解したことにはならない。個物や属性の個数を数えず、同じ関係についての理解を比較する。 同じ属性の表現をより多く理解しても、神について捉えた内容が必ず増えるとは限らない。個物を多く理解することと神を深く理解することの程度を結ぶ条件が要る。 共通モデルでは、直観の前提を表す印が属性1を指す一方、結論が対象とする個物6は属性2を表現する。適用に同一属性を要求する読みではこの事例をそのまま使えない。また、存在が属性に属するだけでその人の理解が増したことにはならない。',
r'''\begin{gathered}
\inferrule{\color{added}\text{個物の理解の増加を当の表現に結ぶ}}
 {\text{第一部命題25の系：当の個物は神の属性を表す}}
 {\mathrm{GraspsExpressionBetter}_{s,t}(h,x,a)}\\[.4em]
\inferrule{\color{added}\text{同じ表現の理解を神の理解に結ぶ}}
 {\mathrm{GraspsExpressionBetter}_{s,t}(h,x,a)}
 {\mathrm{UnderstandsGodBetter}_{s,t}(h,g)}
\end{gathered}''','ThroughII.V24','Ethica/Closed/CausalUnderstandingOfAffects.lean')

edit('V','命題25','V.25',
r'''\begin{gathered}
\Gamma_{V25}(h)\to\exists g,a,e,q\,[\mathrm{God}(g)\land\mathrm{AttributeOf}(a,g)
  \land\mathrm{Virtue}(h,e)\land\mathrm{Effort}(h,e)\\[-.2em]
 {}\land\mathrm{ThroughAttribute}(h,e,a,q)\land\mathrm{Third}_h(q)
 \land\mathrm{Perceives}(h,q)\land\mathrm{Adequate}(q)\\[-.2em]
 {}\land\forall x\,(\mathrm{CognitiveVirtue}(h,x)\to
  \mathrm{VirtueAtMost}_h(x,e)\land\mathrm{EffortAtMost}_h(x,e))].
\end{gathered}''',
'第四部命題28で、神の認識を対象とする候補が、比較対象となる認識上の徳に劣らないことを得る。その同じ行為に、神の属性から第三種の認識が成立する接続を要する。神について何かを知るだけで第三種の認識になるわけではない。第四部命題22の系でその徳が自己保存の努力に属することを確認し、同じ行為について徳の比較を努力の比較に移す。原文が参照する第五部命題24の漸増比較を直接用いる代わりに、第四部命題28の上界を使う。 神が最高の認識対象であることから、神に関わる認識の方法のうち第三種だけが最高の力を行使するとは従わない。対象の順位と対象に達する仕方の順位を区別する。 共通モデルで第三種の認識に結びつけた行為106は、第三部命題7と第四部命題22の系によって同じ人の自己保存の努力と効用に結びつく。他のすべての認識を比較し、この行為が上界だと示したわけではない。',
r'''\begin{gathered}
\inferrule{\text{第二部命題41の認識の分類}}
 {\begin{gathered}\text{第四部命題28：認識上の徳の上界}\\
 \color{added}\text{同じ認識の徳を第三種の認識に結ぶ}\end{gathered}}
 {\mathrm{Third}_h(q)\land\mathrm{Adequate}(q)}\\[.5em]
\inferrule{\color{added}\text{同じ行為における徳の比較を努力に移す}}
 {\text{第四部命題22の系：}\;\mathrm{Effort}(h,e)\quad
   \mathrm{VirtueAtMost}_h(x,e)}
 {\mathrm{EffortAtMost}_h(x,e)}
\end{gathered}''','ThroughIVAgency.V25','Ethica/Closed/CausalUnderstandingOfAffects.lean')

edit('V','命題26','V.26',
r'''\begin{gathered}
\mathrm{SameIntuitiveEnd}_{s,t}(h,x)\land\mathrm{BetterDisposed}_{s,t}(h,x)\\
 {}\to\mathrm{MoreDetermined}_{s,t}(h,x)\land\mathrm{DesiresMore}_{s,t}(h,x).
\end{gathered}''',
'原文は第三種の認識に適していることをその認識へ決定されることへ移し、感情定義1で欲望に結ぶ。今できることが増えるだけで、それをより強く欲するとは限らない。同じ第三種の認識を目指す二つの場合でのみ、適性の差が決定の差になる条件と、決定の差が欲望の差になる条件を分ける。いずれも数値尺度や一般的な能力と動機の一致を仮定しない。 ある仕方で理解する能力が高まっても、その対象を現に知ろうとする欲望が強まるとは限らない。適性から当の行為への現実の決定へ、さらに欲望の強さへ移るには条件が要る。 比較の添字を可能世界とする必要はない。この検査では同じ人・同じ理解の目標のもとで、十全な前提が使える段階と使えない段階を比べた。測定された欲望の大小ではなく、同じ導出に向かう決定を対応させる解釈である。',
r'''\inferrule{\color{added}\text{同じ決定の差を欲望の差へ移す}}
 {\inferrule{\color{added}\text{同じ目的への適性の差を決定の差へ移す}}
  {\mathrm{SameIntuitiveEnd}_{s,t}(h,x)\quad\mathrm{BetterDisposed}_{s,t}(h,x)}
  {\mathrm{MoreDetermined}_{s,t}(h,x)}}
 {\mathrm{MoreDetermined}_{s,t}(h,x)\land\mathrm{DesiresMore}_{s,t}(h,x)}''','ThroughII.V26','Ethica/Closed/CausalUnderstandingOfAffects.lean')

edit('V','命題27','V.27',
r'''\Gamma_{V27}(h,g,q)\to\mathrm{GreatestJoy}(h,q)\land
 \exists k\,[\mathrm{OwnPowerSeen}(h,q,k)\land\mathrm{GreatestSatisfaction}(h,q)].''',
'第三種の認識から最高の満足が出るという原文を、認識上の上界に達した当の認識について照合する。第二部命題43からその同じ観念の反省を得るが、反省が自己の力の認識になることと、認識上の充足が喜びとなることは区別する。第五部命題25・24を引く原文に対し、この定理は認識上の上界に達する条件を明示する。任意の第三種の認識が直ちに最高の喜びを生むとはいわない。 より高い完全性に達することと、そこへの移行の喜びが最大であることは別である。出発点が違えば、到達点が高い場合にも完全性の増加は小さくなりうる。 共通モデルで反省の観念は、第三種の認識の結論と数的に異なり、その形式的様態を表す。反省の観念も十全だが、この事例だけで満足の強さが最大であるとはいえない。',
r'''\begin{gathered}
\inferrule{\color{added}\text{認識の完全性を最高の喜びに結ぶ}}
 {\color{added}\text{第三種の認識がこの比較の上界に達する}}
 {\mathrm{GreatestJoy}(h,q)}\\[.4em]
\inferrule{\color{added}\text{最高の喜びと自己観察を満足に結ぶ}}
 {\mathrm{GreatestJoy}(h,q)\quad\text{第二部命題43：反省}\quad
   \color{added}\text{当の反省で自己の力を捉える}}
 {\exists k\,[\mathrm{OwnPowerSeen}(h,q,k)\land\mathrm{GreatestSatisfaction}(h,q)]}
\end{gathered}''','ThroughIIConstitution.V27','Ethica/Closed/CausalUnderstandingOfAffects.lean')

edit('V','命題28','V.28',
r'''\begin{gathered}
\Gamma_{V28}\to (\forall j\,[\mathrm{FirstOnly}_h(j)\to\neg\mathrm{DesiresVia}(h,j)])\\
 {}\land\mathrm{ThirdFrom}(h,i,q)\land\mathrm{DesiresVia}(h,i).
\end{gathered}''',
'第一種だけに由来する観念は、第二部命題42の補完が与える条件では十全でない。その観念が第三種の認識への欲望の十全な根拠になることを排除する。他方、第二種の観念を実際に前提の一つとして第三種の認識が導かれる場合、第二部命題40でその帰結が十全だと確かめる。特定のこの経路が欲望を生むという接続を分ける。第一種の経験が偶然に動機になる場合や、第二種の観念が常に第三種を生むという主張は対象外である。 認識を得るための十全な導出と、それを知ろうとする努力のきっかけは別である。第一種の表象が探索のきっかけとなることは、その表象から第三種の認識を導出できることを意味しない。 共通モデルで、共通の性質を捉える十全な観念を理性の前提として用い、同じ人のうちで、属性の本質から個物の本質へ至る実際の一つの導出を確かめた。感覚だけから得た観念にはその生産的な役割を与えなかった。ここでの欲望は理解の導出に即したもので、単に知りたいと願う心理とは区別する。',
r'''\begin{gathered}
\inferrule{\text{第二部命題42の第一種だけの場合}}
 {\color{added}\text{生産的な欲望には十全な出発点が要る}}
 {\forall j\,[\mathrm{FirstOnly}_h(j)\to\neg\mathrm{DesiresVia}(h,j)]}\\[.5em]
\inferrule{\color{added}\text{実現した同じ認識から欲望へ移す}}
 {\inferrule{\color{added}\text{第二種の当の前提に第三種の帰結を結ぶ}}
 {\text{第二部命題40：十全な帰結}\quad i\in ps}
 {\mathrm{ThirdFrom}(h,i,q)}}
 {\mathrm{ThirdFrom}(h,i,q)\land\mathrm{DesiresVia}(h,i)}
\end{gathered}''','ThroughIIConstitution.V28','Ethica/Closed/CausalUnderstandingOfAffects.lean')

edit('V','命題32','V.32',
r'''\begin{gathered}
\Gamma_E\to\exists g,a,k\,[\mathrm{Seed}(g,a,k)\land
 \forall q,x\,(\Delta(h,k,q,x)\to\\[-.2em]
 \mathrm{SelfView}(h,q)\land\mathrm{Fulfilled}(h,q)\land\mathrm{EternalCause}(h,g,q))].
\end{gathered}''',
'同じ属性の観念を起点として第三種の認識が成り立つ場合を命題31で確かめる。そこから自己の認識と喜びが生じること、およびその喜びの原因を神として捉えることは別の接続である。命題31が用いる命題30を通じて同じ神を固定する。原文が命題27でいう最高の満足をそのまま全事例に要求せず、指定された同じ経路での自己認識・充足・永遠の原因を示す。 第三種認識から自己満足が生じることを、ある人の各々の第三種認識に分配するには、そのどの認識と喜びが対応するかを明示する必要がある。段階全体の自己満足から、一つひとつの行使に伴う同じ原因としての神の観念までは出ない。 共通モデルでは永遠の相に関わる知的愛の経路が成り立つが、それに関わる観念の様態106は時間内の喜びとして記録されていない。',
r'''\begin{gathered}
\inferrule{\text{第五部命題31と}\ \color{added}\text{同じ認識に自己の認識と充足が伴う}}
 {\mathrm{Seed}(g,a,k)\quad\Delta(h,k,q,x)}
 {\mathrm{SelfView}(h,q)\land\mathrm{Fulfilled}(h,q)}\\[.5em]
\inferrule{\color{added}\text{同じ依存の認識から永遠の原因へ移す}}
 {\text{第五部命題30：同じ神への依存}\quad \mathrm{SelfView}(h,q)}
 {\mathrm{EternalCause}(h,g,q)}
\end{gathered}''','ThroughVEternalKnowledge.V32','Ethica/Closed/IntuitiveDerivation.lean')

# These two existing declarations already implement the audited route
# against the same Part I / II models. Preserve their exact annotated trees.
index.extend((
    ('II.1','II','EthicaPartII.Extended.II01','Ethica/PartII/II01To03.lean'),
    ('II.2','II','EthicaPartII.Extended.II02','Ethica/PartII/II01To03.lean'),
))

edit('II','命題4','II.4',
r'''\begin{gathered}
G(g)\to\exists i\,[\mathrm{Full}(i,g)\land\forall d\,(I_G(d,\mu(i))\leftrightarrow d=g)\\[-.25em]
 {}\land\forall j\,(\mathrm{Full}(j,g)\to i=j)].
\end{gathered}''',
'命題3で得た一つの包括観念を固定する。第一部命題14の系1は神の唯一性、命題30は内容の範囲に関わる。観念の内容条件を揃えても、それだけから二つの観念が数的に同一だとはいえない。II-B4cはその追加の同定であり、包括観念が存在し内容条件が固定されれば命題4の一意性と同値になる。内在先の唯一性と観念自体の唯一性を区別する。',
r'''\begin{gathered}
\inferrule{\text{第二部命題3}}
 {G(g)}
 {\exists i\,[\mathrm{Full}(i,g)\land\forall d\,(I_G(d,\mu(i))\leftrightarrow d=g)]}\\[.5em]
\inferrule{\text{第一部命題30・14の系1と}\
  \color{added}\text{\hyperlink{II-B4a}{II-B4a}・\hyperlink{II-B4b}{II-B4b}}}
 {\mathrm{Full}(i,g)\quad\mathrm{Full}(j,g)}
 {\forall y\,(\mathrm{Content}(i,y)\leftrightarrow\mathrm{Content}(j,y))}\\[.5em]
\inferrule{\color{added}\text{\hyperlink{II-B4c}{II-B4c}}}
 {\text{同じ内容をもつ二つの包括観念}}
 {i=j}
\end{gathered}''','ThroughII.II04','Ethica/Closed/FormalIdeas.lean')

edit('II','命題6','II.6',
r'''\begin{gathered}
\Gamma_{II6}(g,x,a)\to C^a(g,\operatorname{ex}(x))
 \land\forall b\,(b\ne a\to\neg C^b(g,\operatorname{ex}(x)))\\[-.25em]
 {}\land\forall r\,(\mathrm{Expl}(g,r,x)\to r=A(a)).
\end{gathered}''',
'当の属性のもとで神が存在の原因となることと、他の属性を介さないことを分ける。第一部命題10により属性を単独で構想することを用い、別属性の形式因はその様態の構想に別属性を混入させるとして排除する。存在の説明資格についても、形式的様態は属性を通して説明されるという共通規約のもとで、その同じ属性に限られる。表象されたものが別の資格で因果的に働けないという意味ではない。 属性どうしを独立に構想できても、ひとつの様態の概念にほかの属性が関与しないことまでは従わない。属性そのものの独立性と、様態を説明する資格の排他性を分ける。',
r'''\begin{gathered}
\inferrule{\color{added}\text{\hyperlink{II-B6c}{II-B6c}}}
 {\text{第一部命題16の系1とその属性への帰属}}
 {C^a(g,\operatorname{ex}(x))}\\[.5em]
\inferrule{\text{第一部命題10と矛盾}\
 \color{added}\text{\hyperlink{II-B6a}{II-B6a}・\hyperlink{II-B6b}{II-B6b}・\hyperlink{II-B6d}{II-B6d}}}
 {\text{当の様態の構想からは違う属性が排除される}}
 {\forall b\,(b\ne a\to\neg C^b(g,\operatorname{ex}(x)))}\\[.5em]
\inferrule{\color{added}\hyperlink{SB-II-2}{\text{SB-II-2}}}
 {\mathrm{Expl}(g,r,x)\quad\text{他の属性は形式因にならない}}
 {r=A(a)}
\end{gathered}''','ThroughII.II06','Ethica/Closed/FormalIdeas.lean')

# Preserve the original paired proof and manuscript numbering of these sections.
index.extend((
    ('II.8','II','EthicaPartII.Extended.II08Conditional','Ethica/PartII/II08.lean'),
    ('II.8c','II','EthicaPartII.Extended.II08cConditional','Ethica/PartII/II08.lean'),
    ('II.9','II','EthicaPartII.Extended.II09FormalModeChain / ThroughII.II09WithFormalRole','Ethica/PartII/II09.lean; Ethica/Closed/FormalIdeas.lean'),
    ('II.9c','II','EthicaPartII.Extended.II09cConditional','Ethica/PartII/II09cII10.lean'),
    ('II.10','II','EthicaPartII.Extended.II10 / EthicaPartII.Extended.II10ForGodFromAbsenceCaseAgreement','Ethica/PartII/II09cII10.lean'),
    ('II.10c','II','EthicaPartII.Extended.II10c','Ethica/PartII/II09cII10.lean'),
))

path=root/'II'/files['II']
text=path.read_text()
if '% II09-FormalRole' not in text:
    first=text.index(r'\subsection*{命題9}')
    last=text.index(r'\subsection*{命題9の系}',first)
    position=text.rindex(r'\Needspace{8\baselineskip}',first,last)
    extra=r'''% II09-FormalRole
\Needspace{8\baselineskip}
\textbf{思惟の資格を明示した補証}\quad
上の列の初項と同じ作用状態 \(z\) について、神が思惟属性のもとでその観念の形式的様態を説明することも示せる。
ここで \(\iota(z)\) は状態 \(z\) の観念、\(\mu\) はその観念の形式的様態を表す。神を思惟属性のもとでの説明者とすることは、列の各段で先行する有限様態を特定することとは別である。原文が引く命題8の系・備考の代わりに、有限な形式的様態への接続 \hyperlink{II-B9a}{\textcolor{added}{II-B9a}} を用いる。命題7の表象対象側の経路はこの補証では使わない。\par
\begin{equation*}
\begin{gathered}
G(g),\,W_0(w),\,z\in Z_w\ \vdash\\
 [\exists a\,(\operatorname{Thought}(a)\land\operatorname{Expl}(g,A(a),\mu(\iota(z))))]\\[-.25em]
 {}\land [\exists s:\mathbb N\to Z_w\,(s(0)=z\land
 \forall k\,\operatorname{Pred}^{I}_w(s(k+1),s(k)))] .
\end{gathered}
\end{equation*}
\begin{equation*}\footnotesize
\inferrule{\text{連言導入}}
 {\begin{gathered}
  \inferrule{\text{本部命題5}}
   {G(g)\quad \inferrule{\color{added}\hyperlink{II-B9a}{\text{II-B9a}}}
     {z\in Z_w}{E(\mu(\iota(z)))}}
   {\exists a\,(\operatorname{Thought}(a)\land\operatorname{Expl}(g,A(a),\mu(\iota(z))))}\\[.55em]
  \inferrule{\text{上の先行列の構成}}
   {W_0(w)\quad z\in Z_w}
   {\exists s:\mathbb N\to Z_w\,[s(0)=z\land \forall k\,\operatorname{Pred}^{I}_w(s(k+1),s(k))]}
 \end{gathered}}
 {\text{同じ }z\text{ について両方が成り立つ}}
\end{equation*}
\Needspace{4\baselineskip}\textbf{照合用Leanコード}\par
{\footnotesize\texttt{FormalIdeas.lean / ThroughII.II09WithFormalRole}}\par

'''
    path.write_text(text[:position]+extra+text[position:])

index.extend((
    ('II.11','II','EthicaPartII.Extended.II11','Ethica/PartII/II11II12.lean'),
    ('II.11c','II','EthicaPartII.Extended.II11c','Ethica/PartII/II11II12.lean'),
    ('II.14','II','EthicaPartII.Extended.II14','Ethica/PartII/II14.lean'),
    ('II.16','II','EthicaPartII.Extended.II16 / ThroughIIConstitution.II16Perceived','Ethica/PartII/II16.lean; Ethica/Closed/AffectionPerception.lean'),
))

path=root/'II'/files['II']
text=path.read_text()
if '% II16-Perceived' not in text:
    first=text.index(r'\subsection*{命題16}')
    last=text.index(r'\subsection*{命題16の系1}',first)
    position=text.rindex(r'\Needspace{8\baselineskip}',first,last)
    extra=r'''% II16-Perceived
\Needspace{8\baselineskip}
\textbf{知覚する精神を明示した補証}\quad
命題13で、精神 \(h\) の直接対象である身体 \(b\) を同定する。
ここで \(D(h,b)\) はこの直接対象関係、\(\operatorname{Qua}(i,h)\) は神がその精神であるかぎりでの観念、\(\operatorname{Perc}(h,i)\) は当の精神による知覚を表す。
両方の本性を含むのは、命題13の知覚経路で得た同じ変状の観念 \(i\) である。
\begin{equation*}
\begin{gathered}
\operatorname{Human}(h),E(h),G(g),D(h,b),\operatorname{Body}(e),
   \operatorname{Joint}(b,e,o)\ \vdash\\
\exists i\,\bigl[\operatorname{RepOcc}(i,b,o)\land E(\mu(i))\land
 \operatorname{Qua}(i,h)\land\operatorname{Perc}(h,i)\\[-.25em]
 {}\land\operatorname{InvolvesNature}(i,b)\land\operatorname{InvolvesNature}(i,e)\bigr].
\end{gathered}
\end{equation*}
\begin{equation*}\footnotesize
\begin{gathered}
\inferrule{\text{本部命題13と}\ \color{added}\hyperlink{II-B16c}{\text{II-B16c}}}
 {\text{同一の直接対象 }b \quad \operatorname{Body}(e)\quad\operatorname{Joint}(b,e,o)}
 {\operatorname{RepOcc}(i,b,o)\land E(\mu(i))\land\operatorname{Qua}(i,h)\land\operatorname{Perc}(h,i)}
 \\[.6em]
\inferrule{\text{上の命題16・同じ観念を使用}}
 {\operatorname{Joint}(b,e,o)\quad \operatorname{RepOcc}(i,b,o)}
 {\operatorname{InvolvesNature}(i,b)\land\operatorname{InvolvesNature}(i,e)}
\end{gathered}
\end{equation*}
\Needspace{4\baselineskip}\textbf{照合用Leanコード}\par
{\footnotesize\texttt{AffectionPerception.lean / ThroughIIConstitution.II16Perceived}}\par

'''
    assert r'\hypertarget{II-B16c}{}' in text
    path.write_text(text[:position]+extra+text[position:])

# A connected V.40 route, with a different, explicit comparison domain.
for pos, (key,part,decl,src) in enumerate(index):
    if key=='V.40':
        index[pos]=(key,part,decl+' / ThroughIIIAgency.V40WithLocatedEffects',src)
        break
else:
    raise ValueError('V.40 missing')
path=root/'V'/files['V']
text=path.read_text()
if '% V40-LocatedEffects' not in text:
    first=text.index(r'\subsection*{命題40}')
    last=text.index(r'\subsection*{命題40の系}',first)
    at=text.rindex(r'\Needspace{8\baselineskip}',first,last)
    extra=r'''% V40-LocatedEffects
\Needspace{8\baselineskip}
\textbf{第三部の能動・受動の判定につないだ補証}\quad
\(x,y\) は現に存在する人間で、\(A_C(h),D_C(h)\) は比較対象 \(C\) に入る \(h\) の能動・受動の効果の集合を表す。
\(Q_C^+(h),Q_C^-(h)\) は、それぞれ十全な観念と非十全な観念を由来とする、同じ範囲の効果の集合である。
\(\subsetneq\) は真部分集合であって、個数や強さの大小ではない。
\begin{equation*}
x<_{P}y\ \Longleftrightarrow\ A_C(x)\subsetneq A_C(y),
\qquad
x<_{P}y\ \Longrightarrow\ D_C(y)\subsetneq D_C(x).
\end{equation*}
\begin{equation*}\footnotesize
\begin{gathered}
\inferrule{\text{第三部命題1・命題3の由来を特定する場合}}
 {\color{added}\hyperlink{SB-V-40a}{\text{比較対象の各効果について観念による由来を特定}}}
 {A_C(h)=Q_C^+(h)\quad D_C(h)=Q_C^-(h)}\\[.6em]
\inferrule{\text{同じ効果について集合の所属を置換}}
 {A_C(h)=Q_C^+(h)\quad D_C(h)=Q_C^-(h)\quad
 \color{added}\text{\hyperlink{SB-V-40b}{SB-V-40b}・\hyperlink{SB-V-40c}{SB-V-40c}}}
 {(x<_{P}y\leftrightarrow A_C(x)\subsetneq A_C(y))\quad
 (x<_{P}y\to D_C(y)\subsetneq D_C(x))}
\end{gathered}
\end{equation*}
\textbf{論証の判定}\quad 第三部命題3が与えるのは、同じ作用がどの観念に由来するかの分類であり、完全性の大小と分類された作用の包含までではない。その比較則は補完である。十全な由来を持つ効果が増えても、新たな非十全な効果が生じないことにはならないため、受動側の条件も分けて置く。精神の部分を比較する系は、この人間同士の補証からは導かない。\par
\Needspace{4\baselineskip}\textbf{照合用Leanコード}\par
{\footnotesize\texttt{PracticalIndependence.lean / ThroughIIIAgency.V40WithLocatedEffects}}\par

'''
    path.write_text(text[:at]+extra+text[at:])

index.append(('V.40c','V','ThroughIIIAgency.V40cFromPartEffects','Ethica/Closed/PracticalIndependence.lean'))
path=root/'V'/files['V']
text=path.read_text()
if '% V40c-PartEffects' not in text:
    first=text.index(r'\subsection*{命題40の系}')
    last=text.index(r'\subsubsection*{命題40の備考（訳）}',first)
    at=text.rindex(r'\Needspace{7\baselineskip}',first,last)
    extra=r'''% V40c-PartEffects
\Needspace{8\baselineskip}
\textbf{同じ精神の二側面を比較する補証}\quad
\(\mathrm{Im}_h\) と \(\mathrm{Int}_h\) は、現に存在する同じ人 \(h\) の想像と知性に属する、今回の比較に入る効果の範囲である。\(\mathrm{Act}_h\) は同じ精神の能動的な効果を集めた集合である。
\begin{equation*}\footnotesize
\begin{gathered}
\inferrule{\text{第三部命題1と同じ作用での能動・受動の排他性}}
 {\color{added}\hyperlink{SB-V-40ca}{\text{比較する想像の各効果には非十全な由来がある}}}
 {\mathrm{Im}_h\cap\mathrm{Act}_h=\varnothing}
 \\[.55em]
\inferrule{\text{第三部命題1}}
 {\color{added}\hyperlink{SB-V-40cb}{\text{比較する知性に十全な由来をもつ効果がある}}}
 {\mathrm{Int}_h\cap\mathrm{Act}_h\ne\varnothing}
 \\[.55em]
\inferrule{\text{本部命題40の逆向きと}\ \color{added}\hyperlink{SB-V-40cc}{\text{比較則}}}
 {\mathrm{Im}_h\cap\mathrm{Act}_h\subsetneq\mathrm{Int}_h\cap\mathrm{Act}_h}
 {\mathrm{Im}_h<_{P}\mathrm{Int}_h}
\end{gathered}
\end{equation*}
\textbf{論証の判定}\quad 比較に入った同じ効果の由来から能動の差を導く。人間同士ではなく、同じ精神の範囲を比較する。この区分の入力自体が命題21・23・29から出ることや、想像する際に精神の他の側面がいっさい能動でないことは結論しない。\par
\Needspace{4\baselineskip}\textbf{照合用Leanコード}\par
{\footnotesize\texttt{PracticalIndependence.lean / ThroughIIIAgency.V40cFromPartEffects}}\par

'''
    path.write_text(text[:at]+extra+text[at:])

for pos, (key,part,decl,src) in enumerate(index):
    if key=='V.42':
        index[pos]=(key,part,decl+' / ThroughVEternalKnowledge.V42WithVirtuousEffect',src)
        break
else:
    raise ValueError('V.42 missing')
path=root/'V'/files['V']
text=path.read_text()
if '% V42-VirtuousEffect' not in text:
    first=text.index(r'\subsection*{命題42}')
    end=text.find(r'\subsubsection*{命題42の備考（訳）}',first)
    assert end>first
    at=text.rindex(r'\Needspace',first,end)
    extra=r'''% V42-VirtuousEffect
\Needspace{8\baselineskip}
\textbf{同じ知的愛から具体的な徳の作用を得る補証}\quad
\(\Gamma_E\) は、現に存在する有限の人間 \(h\) と、その身体を直接の対象として、自己と身体を永遠の相のもとで理解する条件である。\(\mathrm{Seed}(g,a,k)\) は神 \(g\) の属性 \(a\) を表す十全な観念 \(k\) を、\(\Delta(h,k,q,x)\) はその \(k\) から個物 \(x\) の本質を説明する同じ観念 \(q\) が導かれることを表す。
\begin{equation*}
\begin{aligned}
\Gamma_E\to\exists g,a,k\,\bigl[&\mathrm{Seed}(g,a,k)\land \forall q,x\,
 (\Delta(h,k,q,x)\to [\mathrm{Blessed}(h,g,q)\\
 &{}\land\exists e\,(\mathrm{RealizesLove}(h,g,q,e)\land \mathrm{Act}(h,e)
        \land \mathrm{Virtue}(h,e)\land \mathrm{FromReason}(h,e))\\
 &{}\land \mathrm{CanRestrain}(h,q)\land\neg \mathrm{RewardForRestraint}(h,q)])\bigr].
\end{aligned}
\end{equation*}
\begin{equation*}\footnotesize
\begin{gathered}
\inferrule{\text{本部命題31・32と32の系の共通補題}}
 {\Gamma_E\quad \Delta(h,k,q,x)}
 {\text{同じ観念 }q\text{ の十全性、充足、知的愛}}\\[.6em]
\inferrule{\color{added}\hyperlink{SB-V-42a}{\text{当の知的愛を実現する作用を特定}}}
 {\text{十全な }q\text{ における知的愛}}
 {\mathrm{RealizesLove}(h,g,q,e)\quad\text{知覚された }q\text{ に由来する }e}\\[.6em]
\inferrule{\text{第三部命題1と第四部命題23・24}}
 {\text{十全な }q\text{ に由来する同じ作用 }e}
 {\mathrm{Act}(h,e)\land\mathrm{Virtue}(h,e)\land\mathrm{FromReason}(h,e)}\\[.6em]
\inferrule{\color{added}\hyperlink{SB-V-42d}{\text{同じ知的愛を能動として扱う}}}
 {\text{同じ }q\text{ における知的愛}}{\mathrm{ActiveLove}(h,q)}\\[.6em]
\inferrule{\color{added}\text{\hyperlink{SB-V-16}{当の知的愛の能動から抑制能力}・\hyperlink{SB-V-17}{報いの排除}}}
 {\mathrm{ActiveLove}(h,q)\quad\text{同じ }q\text{ の充足}}
 {\mathrm{CanRestrain}(h,q)\land\neg \mathrm{RewardForRestraint}(h,q)}
\end{gathered}
\end{equation*}
\textbf{論証の判定}\quad 具体的な作用の徳は、知的愛の語義に置くのではなく、同じ精神の十全な観念から第四部命題23によって導く。知的愛による喜びの度合いを増すと受動がさらに減るという比較経路は、この作用の存在証明とは別である。抑制能力は、具体的な作用の存在から別に仮定するのではなく、命題42本論と同じ知的愛の能動から導く。これはすべての欲望の現実の抑制を意味しない。\par
\Needspace{4\baselineskip}\textbf{照合用Leanコード}\par
{\footnotesize\texttt{FreedomFromIntuition.lean / ThroughVEternalKnowledge.V42WithVirtuousEffect}}\par

'''
    path.write_text(text[:at]+extra+text[at:])

# Put the concrete act in the main proposition, before its comparison.
path=root/'V'/files['V']
text=path.read_text()
marker='% V42-VirtuousEffect'
comp=r'\subsection*{命題42の比較経路（Lean補足）}'
schol=r'\subsubsection*{命題42の備考（訳）}'
main_block=text.index(marker)
comp_block=text.rindex(r'\Needspace',0,text.index(comp))
if main_block>comp_block:
    end=text.rindex(r'\Needspace',0,text.index(schol,main_block))
    text=text[:comp_block]+text[main_block:end]+text[comp_block:main_block]+text[end:]
    path.write_text(text)

edit('V','命題42の比較経路（Lean補足）','V.42x',
r'''\begin{aligned}
 &\Gamma_{\mathrm{stage}}(h,b,e,s,t)\to
 \exists g,a,k\,\bigl[\mathrm{Seed}(g,a,k)\land\\[-.3em]
 &\quad\bigl(\mathrm{Classified}_t(h,k)\to\forall q\,
   (\mathrm{Love}(h,g,q)\land\mathrm{MoreJoy}_{s,t}(h,g,q)\to\\
 &\hspace{34mm}
   \mathrm{MoreGoverned}_{s,t}(h,e)\land
   \mathrm{LessPassive}_{s,t}(h,e)\land\mathrm{LessBadPassivity}_{s,t}(h))\bigr)\bigr].
\end{aligned}''',
r'$\Gamma_{\mathrm{stage}}$ は、現に存在する人間とその身体についての基本条件 $\Gamma_E$ に加え、同じ感情の側面を二時点で比較し、保持される内容の集合が真に増えたことを含む。$\mathrm{Classified}_t$ は後の集合の各内容が、第二種で捉えられる現実の事物か、選んだ種 $k$ から第三種で実際に導出された本質のいずれかであること。命題3の系は特定の感情について、命題38は精神が受ける有害な受動について働く。より深い享受だけから保持内容の増加は導かない。',
r'''\begin{gathered}
\inferrule{\text{本部命題3の系}}
 {\inferrule{\color{added}\hyperlink{SB-V-42xa}{\text{享受と同じ側面についての知識}}}
 {\mathrm{Love}(h,g,q)\quad\mathrm{MoreJoy}_{s,t}(h,g,q)\quad
 \mathrm{SameAspect}(h,e,s,t)}
 {\mathrm{MoreKnown}_{s,t}(h,e)}}
 {\mathrm{MoreGoverned}_{s,t}(h,e)\land\mathrm{LessPassive}_{s,t}(h,e)}\\[.6em]
\inferrule{\text{本部命題38}}
 {\mathrm{Retained}_s(h)\subsetneq\mathrm{Retained}_t(h)\quad\mathrm{Classified}_t(h,k)}
 {\mathrm{LessBadPassivity}_{s,t}(h)}
\end{gathered}''',
'ThroughVEternalKnowledge.V42CompareSameStages','Ethica/Closed/FreedomFromIntuition.lean')

path=root/'V'/files['V']
text=path.read_text()
marker='命題34の系で別に扱う。'
extra=' 共通モデルでは身体が持続する時点の悲しみと、別の観念に属する知的愛の永遠の相を区別した。これらを一つの感情の前後の状態とはしない。'
assert marker in text
if extra not in text:
    path.write_text(text.replace(marker,marker+extra,1))
index.append(('V.34','V','ThroughVEternalKnowledge.V34','Ethica/Closed/IntellectualLoveAspects.lean'))
index=[(pid,part,decl+' / IV22cFirstIntrinsicBasis / IV22cFirstInConception' if pid=='IV.22c' else decl+' / II04UniqueContent / II04FixedContent' if pid=='II.4' else decl+' / IV16WithFixedPresentation' if pid=='IV.16' else decl+' / V02ConsideredCause' if pid=='V.2' else decl+' / V04AtRecognizedChange' if pid=='V.4' else decl+' / V09WithinOneAffect' if pid=='V.9' else decl+' / V14AtRecognizedChange' if pid=='V.14' else decl+' / V15AcrossContributors' if pid=='V.15' else decl+' / III53AcrossContributors' if pid=='III.53' else decl+' / III21PresentedDirection' if pid=='III.21' else decl+' / III22Presented' if pid=='III.22' else decl+' / III23PresentedDirection' if pid=='III.23' else decl+' / III24Presented' if pid=='III.24' else decl,src) for pid,part,decl,src in index]
scoped_practical={'IV.24':'ThroughIVAgency.IV24OriginSplit','IV.26':'ThroughIVAgency.IV26FromRegisteredPremises','IV.27':'ThroughIVAgency.IV27AtDerivedTarget'}
index=[(pid,part,decl+' / '+scoped_practical[pid],src+'; ScopedRationalEffort.lean')
       if pid in scoped_practical else (pid,part,decl,src) for pid,part,decl,src in index]
index=[(pid,part,decl+' / ThroughIVAgency.IV28OrdersForSameTargets / ThroughIVAgency.IV28ScopedCognitiveAndAct' if pid=='IV.28' else decl,src+'; ScopedRationalEffort.lean' if pid=='IV.28' else src)
       for pid,part,decl,src in index]
index=[(pid,part,decl+' / ThroughIVAgency.IV30DestructiveBodyEpisode' if pid=='IV.30' else decl,src+'; OperativeCommonAttribute.lean' if pid=='IV.30' else src)
       for pid,part,decl,src in index]
index=[(pid,part,decl+' / ThroughIVAgency.IV31GoodFromWitnessedTransfer' if pid=='IV.31' else decl,src+'; OperativeCommonAttribute.lean' if pid=='IV.31' else src)
       for pid,part,decl,src in index]
index=[(pid,part,decl+' / ThroughIVAgency.IV31cGoodIffSomeCertifiedEpisode' if pid=='IV.31c' else decl,src+'; OperativeCommonAttribute.lean' if pid=='IV.31c' else src)
       for pid,part,decl,src in index]
index=[(pid,part,decl+' / ThroughIVAgency.IV32NoPositiveGroundAtPassiveEffect' if pid=='IV.32' else decl,src)
       for pid,part,decl,src in index]
index=[(pid,part,decl+' / ThroughIVAgency.IV33FromLocatedPassions' if pid=='IV.33' else decl,src)
       for pid,part,decl,src in index]
index=[(pid,part,decl+' / ThroughIVAgency.IV34ContrarietyAtBothDestructiveEpisodes' if pid=='IV.34' else decl,src)
       for pid,part,decl,src in index]
index=[(pid,part,decl+' / ThroughIVAgency.IV35ReasonedDeedsAndScopedCounterpartGood' if pid=='IV.35' else decl,src)
       for pid,part,decl,src in index]
index=[(pid,part,decl+' / ThroughIIConstitution.IV36GreatestIffDivineBearer' if pid=='IV.36' else decl,
        src+'; ScopedCommonGood.lean' if pid=='IV.36' else src) for pid,part,decl,src in index]
index=[(pid,part,decl+' / ThroughIIConstitution.IV37SharedCognitivePlanIff' if pid=='IV.37' else decl,src)
       for pid,part,decl,src in index]
index=[(pid,part,decl+' / ThroughIVAgency.IV38InputIdeaRosterInclusion' if pid=='IV.38' else decl,src)
       for pid,part,decl,src in index]
index=[(pid,part,decl+' / ThroughIVAgency.IV39NoStrictBroadeningWithSameOperations' if pid=='IV.39' else decl,src)
       for pid,part,decl,src in index]
index=[(pid,part,decl+' / ThroughIVAgency.IV40AtMembersDerivedTarget' if pid=='IV.40' else decl,src)
       for pid,part,decl,src in index]
index=[(pid,part,decl+' / ThroughIIIAgency.IV41OperationLevelValenceAndWarrant' if pid=='IV.41' else decl,src)
       for pid,part,decl,src in index]
index=[(pid,part,decl+' / ThroughIVAgency.IV42MixedRangesIncomparable' if pid=='IV.42' else decl,src)
       for pid,part,decl,src in index]
index=[(pid,part,decl+' / ThroughIVAgency.IV43PainWithNamedInput' if pid=='IV.43' else decl,src)
       for pid,part,decl,src in index]
index=[(pid,part,decl+' / ThroughIVAgency.IV44RankOfNamedDesires' if pid=='IV.44' else decl,src)
       for pid,part,decl,src in index]
index=[(pid,part,decl+' / ThroughIIIEmbodied.IV45c2AtNamedObstruction' if pid=='IV.45c2' else decl,src)
       for pid,part,decl,src in index]
index=[(pid,part,decl+' / ThroughIIIEmbodied.IV46LaterJoyAfterCessation' if pid=='IV.46' else decl,src)
       for pid,part,decl,src in index]
index=[(pid,part,decl+' / ThroughIVAgency.IV47IndirectWithNamedInput' if pid=='IV.47' else decl,src)
       for pid,part,decl,src in index]
index=[(pid,part,decl+' / ThroughIVAgency.IV48NotReasonAtSameObjectMismatch' if pid=='IV.48' else decl,src)
       for pid,part,decl,src in index]
index=[(pid,part,decl+' / ThroughIIIEmbodied.IV49AcceptsExactPresentedPraise' if pid=='IV.49' else decl,src)
       for pid,part,decl,src in index]
index=[(pid,part,decl+' / ThroughIIIEmbodied.IV50RationalAidMotiveAtNamedEnd' if pid=='IV.50' else decl,src)
       for pid,part,decl,src in index]
index=[(pid,part,decl+' / ThroughIIIEmbodied.IV51ActiveAtSameReasonEffect' if pid=='IV.51' else decl,src)
       for pid,part,decl,src in index]
index=[(pid,part,decl+' / ThroughIIIEmbodied.IV52TopRequiresRationalOrigin' if pid=='IV.52' else decl,src)
       for pid,part,decl,src in index]
index=[(pid,part,decl+' / ThroughIIIEmbodied.noVirtueOrReasonInThisSadEffect' if pid in {'IV.53','IV.54'} else decl,src)
       for pid,part,decl,src in index]
index=[(pid,part,decl+' / ThroughIIIEmbodied.IV56ReflectsBasisOfVirtuousEffect' if pid=='IV.56' else decl,src)
       for pid,part,decl,src in index]
index=[(pid,part,decl+' / ThroughIIIEmbodied.IV58GloryForNamedRationalDeed' if pid=='IV.58' else decl,src)
       for pid,part,decl,src in index]
index=[(pid,part,decl+' / ThroughIIIEmbodied.IV60OmittedProperPart' if pid=='IV.60' else decl,src)
       for pid,part,decl,src in index]
index=[(pid,part,decl+{'IV.61':' / ThroughIIIEmbodied.IV61ExecutableForNamedAdequateDesire','IV.62':' / ThroughIIConstitution.IV62ProfileWithoutTemporalLabel'}.get(pid,''),src)
       for pid,part,decl,src in index]
index=[(pid,part,decl+{'IV.63':' / ThroughIIIEmbodied.noVirtueOrReasonInThisSadEffect','IV.64':' / ThroughIIIAgency.IV64WithExactPassiveWitness'}.get(pid,''),src)
       for pid,part,decl,src in index]
index=[(pid,part,decl+' / ThroughIIConstitution.IV66MatchedOptionComparison' if pid=='IV.66' else decl,src)
       for pid,part,decl,src in index]
index=[(pid,part,decl+' / ThroughIIIEmbodied.IV67NoFearAsThisMotive' if pid=='IV.67' else decl,src)
       for pid,part,decl,src in index]
index=[(pid,part,decl+' / ThroughIIIAgency.IV69CounteraffectInNamedCase' if pid=='IV.69' else decl,src)
       for pid,part,decl,src in index]
index=[(pid,part,decl+' / ThroughIVAgency.IV71MaximumAmongComparablePairsRequiresTwoFree' if pid=='IV.71' else decl,src)
       for pid,part,decl,src in index]
index=[(pid,part,decl+' / ThroughIIIEmbodied.IV73RationalParticipationWithoutFear' if pid=='IV.73' else decl,src)
       for pid,part,decl,src in index]
index=[(pid,part,decl+' / ThroughII.V01ScopedOrderTransport' if pid=='V.1' else decl,src)
       for pid,part,decl,src in index]
index=[(pid,part,decl+' / ThroughIIIAgency.V03SameEffectConversionExcludesRetainedPassivity' if pid=='V.3' else decl,src)
       for pid,part,decl,src in index]
index=[(pid,part,decl+' / ThroughIIIEmbodied.V06LowerChargeAtSameTarget' if pid=='V.6' else decl,src)
       for pid,part,decl,src in index]
index=[(pid,part,decl+' / ThroughIIIEmbodied.V07BlockedPresenceFromRepresentedTrace' if pid=='V.7' else decl,src)
       for pid,part,decl,src in index]
index=[(pid,part,decl+' / ThroughIIConstitution.V10AdequateDerivationWithNamedMentalOrder' if pid=='V.10' else decl,src)
       for pid,part,decl,src in index]
index=[(pid,part,decl+' / ThroughIIConstitution.V12BindingFromRecalledAdequateCue' if pid=='V.12' else decl,src)
       for pid,part,decl,src in index]
index=[(pid,part,decl+' / ThroughIIConstitution.V13RepeatedDateDoesNotExtend' if pid=='V.13'
       else decl+' / ThroughIIConstitution.V14AdequateAspectAndDependence' if pid=='V.14' else decl,src)
       for pid,part,decl,src in index]
index=[(pid,part,decl+' / ThroughIIIEmbodied.V16OccasionCoverage' if pid=='V.16' else decl,src)
       for pid,part,decl,src in index]
index=[(pid,part,decl+' / EthicaClosed.V17NoDivineExpressionChange' if pid=='V.17'
       else decl+' / ThroughIIIEmbodied.V18SameAdequateOriginExcludesSadness' if pid=='V.18' else decl,src)
       for pid,part,decl,src in index]
index=[(pid,part,decl+' / ThroughIIIEmbodied.V19NoOrdinaryReturn' if pid=='V.19'
       else decl+' / ThroughIIIEmbodied.V20StrengthFromNewJointCause' if pid=='V.20' else decl,src)
       for pid,part,decl,src in index]
index=[(pid,part,decl+' / ThroughIIConstitution.V21RecallNeedsOwnCarrier' if pid=='V.21'
       else decl+' / ThroughVEternal.V22ProjectedEssenceIdea' if pid=='V.22' else decl,src)
       for pid,part,decl,src in index]
index=[(pid,part,decl+' / ThroughVEternal.V23NecessaryIdeaOfDirectBody' if pid=='V.23'
       else decl+' / ThroughII.V24ImprovedGraspOfExpression' if pid=='V.24' else decl,src)
       for pid,part,decl,src in index]
index=[(pid,part,decl+' / ThroughIVAgency.V25EffortAndAdequacyBeforeRanking' if pid=='V.25' else decl,src)
       for pid,part,decl,src in index]
index=[(pid,part,decl+' / ThroughIIConstitution.V27OwnPowerBeforeMaximalSatisfaction' if pid=='V.27'
       else decl+' / ThroughIIConstitution.V28FromActualRationalPremise' if pid=='V.28' else decl,src)
       for pid,part,decl,src in index]
index=[(pid,part,decl+' / ThroughVEternalKnowledge.V29RoutesFromOwnEssentialBody' if pid=='V.29'
       else decl+' / ThroughVEternalKnowledge.V30DependenceOfMindAndItsBody' if pid=='V.30' else decl,src)
       for pid,part,decl,src in index]
index=[(pid,part,decl+' / ThroughVEternalKnowledge.V31AdequacyFromSingletonDerivation' if pid=='V.31' else decl,src)
       for pid,part,decl,src in index]
index=[(pid,part,decl+' / ThroughVEternalKnowledge.V33EternalAspectFromActualRoute' if pid=='V.33'
       else decl+' / ThroughVEternalKnowledge.V34NoDatedPassionWithoutThisBody' if pid=='V.34' else decl,src)
       for pid,part,decl,src in index]
index=[(pid,part,decl+' / ThroughVEternalKnowledge.V35DivineSelfConceptionBeforeLove' if pid=='V.35'
       else decl+' / ThroughVEternalKnowledge.V36SameGodForFiniteDependence' if pid=='V.36' else decl,src)
       for pid,part,decl,src in index]
index=[(pid,part,decl+' / ThroughVEternalKnowledge.V37NoRemovalOfTrueAspect' if pid=='V.37'
       else decl+' / ThroughVEternalKnowledge.V38ReasonedContentProtection' if pid=='V.38' else decl,src)
       for pid,part,decl,src in index]
index=[(pid,part,decl+' / ThroughVEternalKnowledge.V39OrderingBeforePrincipalEpisode' if pid=='V.39'
       else decl+' / ThroughIIIAgency.V40LocatedOriginsDisjoint' if pid=='V.40' else decl,src)
       for pid,part,decl,src in index]
index=[(pid,part,decl+' / ThroughIVVirtue.V41PriorityFromAvailableUtility' if pid=='V.41'
       else decl+' / ThroughVEternalKnowledge.V42RealizedVirtuousAct' if pid=='V.42' else decl,src)
       for pid,part,decl,src in index]
index=[(pid,part,decl+' / ThroughIVAgency.IV28ScopedCognitiveActAndIntrinsicEffort' if pid=='IV.28' else decl,src)
       for pid,part,decl,src in index]
index=[(pid,part,decl+' / ThroughIVAgency.V25EffortFromActuallyDerivedThirdKind' if pid=='V.25' else decl,src)
       for pid,part,decl,src in index]
index=[(pid,part,decl+' / ThroughIIConstitution.II49DependenceWithoutNumericalIdentity / ThroughIIConstitution.II49IdentityIfI04ProfilesAgree' if pid=='II.49' else decl,src)
       for pid,part,decl,src in index]
index=[(pid,part,decl+' / ThroughIIConstitution.II48ForDeterminateWilling' if pid=='II.48' else decl,src)
       for pid,part,decl,src in index]
index.append(('I.7 範囲を限った別経路','I','EthicaPartI.Extended.I07FromObtaining','Ethica/I05I06Proof.lean'))
index.append(('I.24 分類との同値','I','EthicaPartI.Audit.i24EquivalentToProducedClassification','Ethica/I24Proof.lean'))
index.append(('I.25 局所補完の照合','I','EthicaPartI.Audit.i25TwoBridgesAgreeAtSharedPair','Ethica/I24cI25.lean'))
index.append(('I.27 解除の試みと作用因','I','EthicaPartI.Audit.i27EquivalentToSomeCauseAtAttempt / EthicaPartI.Audit.i29OperationInvariantWhenBothCasesAttempt','Ethica/I26I27Audit.lean'))
index.append(('I.29 作用の事例間比較','I','EthicaPure.Audit.i29OperationIffCauseTransport / EthicaPure.Audit.i29AndI33FailEvenWithI26I27OneActualAttempt / EthicaPure.Audit.i29AndI33HoldWhileFixedTargetsCauseChanges','Ethica/Pure/OperativeOrderModelAudit.lean'))
index.append(('I.33 秩序と神の一意性','I','EthicaPartI.Audit.i33B100AtPairIffSameOrder / EthicaPartI.Audit.i33UnderI29IffAllOrdersSame / EthicaPartI.Audit.i33DifferentLabelsWithUniqueGodAndSameEffects','Ethica/I32I33Audit.lean'))
index.append(('I.18 知性の範囲との区別','I','EthicaPartI.Audit.i18CanHoldWithoutB57Coverage','Ethica/I17I18Audit.lean'))
index=[(pid,part,decl+' / ThroughII.II04ActualContentIffIntellectScope / ThroughII.II04SameTokenViaFormalMode' if pid=='II.4' else decl,src)
       for pid,part,decl,src in index]
index.append(('II.5 候補の一意性を使わない形式因','II','EthicaClosed.CandidateNeutralIdeaLaws.II05ForActualIdea','Ethica/Closed/CandidateNeutralFormalIdeas.lean'))
index.append(('II.7 同じ中間観念を保つ経路','II','ThroughII.II07LiftAlongTagSection / ThroughII.II07ProjectTypedIdeaPath','Ethica/Closed/CoherentIdeaPaths.lean'))
index.append(('II.9 形式因の列を対象へ戻せる範囲','II','ThroughII.II09ProjectAlignedFormalPath','Ethica/Closed/CoherentIdeaPaths.lean'))
index.append(('II.11 類内有限性と存在の規定','II','ThroughIIConstitution.II11DeterminationIfFiniteKind','Ethica/Closed/ConstitutiveNecessity.lean'))
index.append(('II.13 身体の全事例での存在と内在事例','II','ThroughIIConstitution.II13PrimaryBodyNecessaryYetNotStable','Ethica/Closed/ConstitutiveNecessity.lean'))
index.append(('II.13 一次観念を固定する一意性の別経路','II','EthicaPartII.Vocabulary.II13DirectUniquenessFromUniquePrimary','Ethica/Closed/DirectObjectUniqueness.lean'))
index.append(('II.13c 感じられる身体と一次観念の同じ証人','II','ThroughIIConstitution.II13cSensedConstitutivePair','Ethica/Closed/SensedConstitution.lean'))
index.append(('II.15 部分観念の因果順序と真部分の区別','II','ThroughIIConstitution.II15OrderedPartsBeforeMereology','Ethica/Closed/OrderedBodyParts.lean'))
index.append(('II.16c1 主たる身体に作用する外部物体の列','II','ThroughIIConstitution.II16c1AlongActualContributorFamily','Ethica/Closed/ActualContributorFamily.lean'))
index.append(('II.16c2 同じ知覚に対応する共同作用','II','ThroughIIConstitution.II16ObservedEpisodeWithBothNatures','Ethica/Closed/ObservedEpisodeScope.lean'))
index.append(('II.21 対象と実在だけで定める結合','II','EthicaPartII.II21TagAndActualSufficeForReflectionUnion','Ethica/Closed/UnionScope.lean'))
index.append(('II.23 個別の身体作用についての反省の証人','II','ThroughIIConstitution.II23OwnReflectedAffectionWitness','Ethica/Closed/SelfAwarenessScope.lean'))
index.append(('II.44c2 共通性から永遠の相への第二経路','II','ThroughIIConstitution.II44c2CommonRoute','Ethica/Closed/RationalCertainty.lean'))
index.append(('II.38c 共通観念の存在に絞った別経路','II','ThroughIIConstitution.II38cWithoutReadoutTransfer','Ethica/Closed/CommonNotionScope.lean'))
index.append(('II.29c 孤立条件を除いた依存関係の検査','II','ThroughIIConstitution.II29cWithoutIsolationFlag','Ethica/Closed/OrdinaryOrderIndependence.lean'))
index.append(('II.24 一つの必要原因だけを補う比較','II','EthicaPartII.singleRequiredCoordinateSuffices / EthicaPartII.missingOtherCoordinateSurvives','Ethica/Closed/ExplanatoryAccessRepair.lean'))
index.append(('III.36c 同じ像の喪失を明記した経路','III','ThroughIIIEmbodied.III36cPresented','Ethica/Closed/AffectiveComparisons.lean'))
index.append(('III.45 像のうちで同じ相手を原因とする経路','III','ThroughIIIEmbodied.III45Presented','Ethica/Closed/TransferredAffects.lean'))
index.append(('III.47 先行する中立性と異なる二つの感情','III','ThroughIIIEmbodied.III47AtEarlierNeutrality','Ethica/Closed/TransferredAffects.lean'))
index.append(('III.50 同じ連想記録から希望または恐れを分類','III','ThroughIIIEmbodied.III50FromRecurrence','Ethica/Closed/AttributionAndVariation.lean'))
index.append(('III.59 能動する悲しみの排除と結論の同値','III','ThroughIIIEmbodied.III59IffExcludesActiveSadness','Ethica/Closed/ActiveAffectAudit.lean'))
index.append(('IV.53・54 徳と理性を否定する別経路','IV','ThroughIIIEmbodied.noVirtueOrReasonFromIII59Conclusion','Ethica/Closed/SelfLimitationAffects.lean'))
index.append(('IV.63 恐れが理性的な動機ではないこと','IV','ThroughIIIEmbodied.IV63FearCannotBeRationalOriginFromIII59','Ethica/Closed/RationalTimeAndFear.lean'))
index.append(('IV.67 受動の認定を用いない恐れの排除','IV','ThroughIIIEmbodied.IV67NoFearAsThisMotiveFromIII59','Ethica/Closed/FreeLifeAndAdequacy.lean'))
index.append(('V.18 同一の作用に限る別経路','V','ThroughIIIEmbodied.V18SameAdequateOriginFromIII59 / ThroughIIIEmbodied.V18FromIII59Conclusion','Ethica/Closed/CausalUnderstandingOfAffects.lean'))
index.append(('V.8 加算的な比較における増加の必要十分条件','V','ThroughIIIEmbodied.V08AdditiveNewCauseExactlyPositive','Ethica/Closed/CausalUnderstandingOfAffects.lean'))
index.append(('V.20 同じ善を享受する他者の像と、愛への支え','V','ThroughIIIEmbodied.V20SameGoodImaginedSupport','Ethica/Closed/CausalUnderstandingOfAffects.lean'))
index.append(('V.20 嫉妬について原文が引用する命題18の経路','V','ThroughIIIEmbodied.V20NoJealousyThroughV18','Ethica/Closed/CausalUnderstandingOfAffects.lean'))
index.append(('V.20 同じ喜びでは妬みの悲しみは成立しない','V','ThroughIIIEmbodied.V20NoEnvyInThisEnjoyedResponse','Ethica/Closed/CausalUnderstandingOfAffects.lean'))
index.extend([('III.31 照合済みの模倣反応から同じ対象への支え','III','ThroughIIIEmbodied.III31OnMatchedImitatedEpisode','Ethica/Closed/ReciprocalImages.lean'),('V.20 同じ反応で支えを得る段階と中立性','V','ThroughIIIEmbodied.V20SupportAtMatchedImitatedEpisode','Ethica/Closed/CausalUnderstandingOfAffects.lean')])
index.append(('V.19 返礼の実現を要する補完と、返礼を求めないという結論の同値','V','ThroughIIIEmbodied.V19FeasibilityPremiseIffNoAim','Ethica/Closed/CausalUnderstandingOfAffects.lean'))
index.append(('V.19 原文の三つの引用から同じ結果への相反する意図まで','V','EthicaPartV.Extended.V19OpposingAimsFromRepresentedLoss','Ethica/PartV/GodAndDuration.lean'))
index.append(('V.19 第三部命題5から局所的な両立排除を得る条件','V','EthicaPartV.Extended.V19LocalCoherenceThroughIII05','Ethica/PartV/GodAndDuration.lean'))
index.append(('III.53 当の自己観察による喜びと、他の寄与を差し引いた増分','III','EthicaPartIII.AssociatedPower.III53JoyCriterionForAttributedAdvance','Ethica/PartIII/AffectiveAssociation.lean'))
index.append(('III.53 二つの増分と他の寄与の差から強さを比べる','III','EthicaPartIII.AssociatedPower.III53StrictContributionOrderAfterOtherEffects','Ethica/PartIII/AffectiveAssociation.lean'))
here=Path(__file__).resolve().parent
(here/'translation-current-map.tsv').write_text(
    'formula\tpart\tLean\tsource\n'+'\n'.join('\t'.join(row) for row in index)+'\n')
decls=list(dict.fromkeys(d if d.startswith(('EthicaPartI.','EthicaPartII.','EthicaPartIII.','EthicaPartIV.','EthicaPartV.','EthicaPure.','EthicaClosed.')) else f'EthicaClosed.{d}' if '.' in d else f'EthicaClosed.{name.split(".")[0]}.{d}'
    for _,_,name,_ in index for d in name.split(' / ')))
imports=('Ethica.Closed.CommonNotionScope','Ethica.Closed.OrdinaryOrderIndependence','Ethica.Closed.ExplanatoryAccessRepair','Ethica.Closed.SelfAwarenessScope','Ethica.Closed.UnionScope','Ethica.Closed.ObservedEpisodeScope','Ethica.Closed.ActualContributorFamily','Ethica.Closed.OrderedBodyParts','Ethica.Closed.SensedConstitution','Ethica.Closed.DirectObjectUniqueness','Ethica.Closed.ConstitutiveNecessity','Ethica.Closed.CoherentIdeaPaths','Ethica.Closed.CandidateNeutralFormalIdeas','Ethica.I17I18Audit','Ethica.Closed.ScopeOfComprehensiveIdea','Ethica.I32I33Audit','Ethica.Pure.OperativeOrderModelAudit','Ethica.I26I27Audit','Ethica.Closed.ScopedAffectRegulation','Ethica.Closed.ScopedCommonGood','Ethica.Closed.FormalIdeas','Ethica.Closed.ConstitutivePerception','Ethica.Closed.ParallelRepresentation','Ethica.Closed.ScopedAgency',
    'Ethica.Closed.PracticalAgency','Ethica.Closed.FreedomFromIntuition','Ethica.Closed.PracticalIndependence','Ethica.Closed.PreservedCognition','Ethica.Closed.BodilyPrincipalLove','Ethica.Closed.AffectionPerception','Ethica.Closed.ReflexiveThought','Ethica.Closed.ReflectivePerception','Ethica.Closed.FiniteEpistemicScope','Ethica.Closed.DurationKnowledge','Ethica.Closed.TruthAndError','Ethica.Closed.CommonUnderstanding','Ethica.Closed.RationalCertainty','Ethica.Closed.DivineKnowledgeAndVolition','Ethica.Closed.EmbodiedEffort','Ethica.Closed.AssociatedAffects','Ethica.Closed.TemporalImages','Ethica.Closed.SocialResponses','Ethica.Closed.ImitatedAffects','Ethica.Closed.PracticalImages','Ethica.Closed.ReciprocalImages','Ethica.Closed.AffectiveComparisons','Ethica.Closed.AffectiveReversals','Ethica.Closed.GratitudeAndConflict','Ethica.Closed.TransferredAffects','Ethica.Closed.AttributionAndVariation','Ethica.Closed.SelfContemplation','Ethica.Closed.ActiveAffectAudit','Ethica.Closed.Persistence','Ethica.Closed.PassivityFoundations','Ethica.Closed.FinitePassivity','Ethica.Closed.PassionStrength','Ethica.Closed.CounterPassion','Ethica.Closed.ConsciousEvaluation','Ethica.Closed.ComparativePresence','Ethica.Closed.ModalComparativePresence','Ethica.Closed.RememberedComparison','Ethica.Closed.EvaluativeRestraint','Ethica.Closed.CompetingDesire','Ethica.Closed.ComparativeDesire','Ethica.Closed.DesireByValence','Ethica.Closed.PracticalJudgments','Ethica.Closed.PracticalVirtue','Ethica.Closed.ReasonedEnds','Ethica.Closed.ScopedRationalEffort','Ethica.Closed.OperativeCommonAttribute','Ethica.Closed.CertainUtility','Ethica.Closed.HighestCognition','Ethica.Closed.SharedUsefulness','Ethica.Closed.PassiveDisagreement','Ethica.Closed.PassionOpposition','Ethica.Closed.RationalAgreement','Ethica.Closed.CommonHighestGood','Ethica.Closed.RationalConcern','Ethica.Closed.SharedGoodConcern','Ethica.Closed.BodilyAptitude','Ethica.Closed.OrganizationalContinuity','Ethica.Closed.CivicUsefulness','Ethica.Closed.DirectValence','Ethica.Closed.WholeBodyValence','Ethica.Closed.LocalPleasure','Ethica.Closed.ExcessiveLoveDesire','Ethica.Closed.HostileAim','Ethica.Closed.GenerousReply','Ethica.Closed.MixedUncertainty','Ethica.Closed.BiasedEsteem','Ethica.Closed.AidWithoutPity','Ethica.Closed.ActiveFavor','Ethica.Closed.RationalSelfSatisfaction','Ethica.Closed.SelfLimitationAffects','Ethica.Closed.DistortedSelfKnowledge','Ethica.Closed.PraiseAndCompany','Ethica.Closed.ReasonForSameOperation','Ethica.Closed.ScopeOfDesire','Ethica.Closed.RationalTimeAndFear','Ethica.Closed.AwarenessAndChoice','Ethica.Closed.ChoiceAcrossTime','Ethica.Closed.FreeLifeAndAdequacy','Ethica.Closed.CourageAndGifts','Ethica.Closed.FriendshipAndFidelity','Ethica.Closed.FreedomWithOthers','Ethica.Closed.AffectOrderAndDetachment','Ethica.Closed.CausalUnderstandingOfAffects','Ethica.PartV.GodAndDuration','Ethica.PartIII.AffectiveAssociation')
(here/'CheckTranslation.lean').write_text('\n'.join(['import '+k for k in imports]+['set_option format.width 94']
    +[f'#check @{d}' for d in decls])+'\n')

# IV.22c operational ordering, distinct from conception priority.
path=root/'IV'/files['IV']
text=path.read_text()
if '% IV22c-FirstIntrinsicBasis' not in text:
    at=text.index(r'\Needspace{8\baselineskip}\subsection*{命題23}')
    path.write_text(text[:at]+r'''% IV22c-FirstIntrinsicBasis
\Needspace{8\baselineskip}
\textbf{補証：どの基礎よりも広く作用を説明するもの}\par
\textit{この補証での定義。} $V_h$ を当人の徳ある作用、$E_h$ をその現実的本質から従う作用、$C_h$ を自己保存の努力から従う作用の集合とする。候補 $P$ は $V_h\subseteq P\subseteq E_h$ を満たす作用の集合である。どの候補も含む候補を、この作用範囲の比較で「第一」と呼ぶ。
\begin{equation*}
 \mathrm{FiniteDeterminate}(h)\;\longrightarrow\;
 \mathrm{First}_h(C_h)\land\forall P\bigl(\mathrm{First}_h(P)\to P=C_h\bigr).
\end{equation*}
\begin{equation*}\footnotesize
\begin{gathered}
\inferrule{\text{第三部命題7・第四部命題22の系の共通補題}}
 {V_h\subseteq C_h\qquad C_h=E_h}{C_h\text{ は候補}}\\[.6em]
\inferrule{\text{候補の定義と }C_h=E_h}{Q\text{ は候補}}{Q\subseteq C_h}\\[.6em]
\inferrule{\text{集合の外延性}}
 {\mathrm{First}_h(P)\quad\mathrm{First}_h(C_h)}
 {C_h\subseteq P\quad P\subseteq C_h\quad\Longrightarrow\quad P=C_h}
\end{gathered}
\end{equation*}
\textbf{論証の判定}\quad 候補に本質の全作用をあらかじめ要求しなくても、すべての候補を含むものは自己保存の努力ただ一つである。これは作用範囲による順位であり、原文のいう構想上の先行関係そのものを比較した結果ではない。\par
\Needspace{4\baselineskip}\textbf{照合用Leanコード}\par
{\footnotesize\texttt{\detokenize{PracticalConsequences.lean / ThroughIVVirtue.IV22cFirstIntrinsicBasis}}}\par

'''+text[at:])

# II.4 represented content as distinct from identity of the idea.
path=root/'II'/files['II']
text=path.read_text()
if '% II04-UniqueContent' not in text:
    at=text.index(r'\subsection*{命題4の局所反例}')
    at=text.rindex(r'\Needspace',0,at)
    path.write_text(text[:at]+r'''% II04-UniqueContent
\Needspace{8\baselineskip}
\textbf{観念が表す内容の一意性}\par
$P$ は「その観念が表すもの」の集合であり、観念そのものではない。二つの観念を同一視する II-B4c を使わなくても、包括観念が表す内容は、それを実際に表す観念があるという意味で一意に定まる。
\begin{equation*}\begin{aligned}
 G(g)\to\exists P\,[&(\exists i\,(\mathrm{Full}(i,g)\land\mathrm{Content}(i,\cdot)=P))\land\\[-.2em]
 &\forall j\,(\mathrm{Full}(j,g)\to\mathrm{Content}(j,\cdot)=P)] .
\end{aligned}\end{equation*}
\textbf{式と推論}\quad 第二部命題3から包括観念を一つ得る。第一部命題30と命題14の系1の結論を、\hyperlink{II-B4a}{II-B4a}・\hyperlink{II-B4b}{II-B4b}を通じて、その観念と任意の別の包括観念に同じように適用する。すると、どちらも神と、神の本性から従い知性の範囲にあるものをちょうど表す。同じものを表すことと、観念自体が一個であることは、ここで分かれる。\par
\Needspace{4\baselineskip}\textbf{照合用Leanコード}\par
{\footnotesize\texttt{\detokenize{FormalIdeas.lean / ThroughII.II04UniqueContent}}}\par
{\footnotesize\texttt{\detokenize{FormalIdeas.lean / ThroughII.II04FixedContent}}}\par

'''+text[at:])

# II.4 countermodel granting the whole conclusion of II.3.
path=root/'II'/files['II']
text=path.read_text()
if '% II04-Complete-Precedent-Countermodel' not in text:
    at=text.index(r'\subsection*{命題5}',text.index(r'\subsection*{命題4の局所反例}'))
    at=text.rindex(r'\Needspace',0,at)
    path.write_text(text[:at]+r'''% II04-Complete-Precedent-Countermodel
\Needspace{7\baselineskip}
\textbf{第二部命題3の結論をすべて認めた反例}\par
別の検査では、第二部の補完をまとめて仮定せず、内容を固定する II-B4a と II-B4b、および命題3から引き継ぐ存在の結論だけを取り出した。この範囲で内容の一意性は成立する。\par
第一部の登録条件を満たすモデルに、ここでの神を表す包括観念を二つ置く。一つは、それを担う様態が必然的に存在し、神のうちにしかない。したがって命題3の照合式をすべて満たす。二つの観念の内容も同じである。それでも観念自体は別なので、命題4の数的な一意性は成り立たない。第二部の全補完を同時に満たすという主張ではない。\par
\Needspace{5\baselineskip}\textbf{照合用Leanコード}\par
{\footnotesize\texttt{\detokenize{FormalIdeas.lean / ComprehensiveContentLaws.uniqueContent}}}\par
{\footnotesize\texttt{\detokenize{ComprehensiveContentAudit.lean / II04CountermodelWithII03Conclusion}}}\par

'''+text[at:])

path=root/'III'/files['III']
text=path.read_text()
if '% III02-Cross-Attribute-Scope' not in text:
    at=text.index(r'\subsubsection*{命題2の備考（訳）}')
    path.write_text(text[:at]+r'''% III02-Cross-Attribute-Scope
\Needspace{8\baselineskip}
\textbf{対応と決定を分ける局所モデル}\par
各事象は、身体側か思惟側かという区別と、変化前か変化後かという状態を持つ。同じ側の「前から後」へは、身体側にも思惟側にも一つの変化がある。両側の前後は同じ状態に対応する。ただし事象自体は別であり、形式的な原因の説明には、それぞれの側の属性だけを認める。
\par\smallskip
この形式的な説明を変えず、身体から思惟への追加の決定関係だけを認めた例と、逆方向だけを認めた例を作れる。属性が異なるだけでは、追加した関係を排除できない。\hyperlink{SB-III-02b}{SB-III-02b}・\hyperlink{SB-III-02c}{SB-III-02c}は、各方向の決定を決定する側の属性による形式的説明に移す。すると第二部命題5・6が排除する説明になる。二つの属性の下での対応は保たれる。これは二方向を別々に試す局所モデルで、第三部全体のモデルではない。\par
\Needspace{5\baselineskip}\textbf{照合用Leanコード}\par
{\footnotesize\texttt{\detokenize{CrossAttributeScope.lean / crossAttributeExclusion}}}\par
{\footnotesize\texttt{\detokenize{CrossAttributeScope.lean / twoRegistersHaveAPositiveCommonRepresentation}}}\par
{\footnotesize\texttt{\detokenize{CrossAttributeScope.lean / crossTransfersAreSeparatelyNeeded}}}\par

'''+text[at:])

path=root/'IV'/files['IV']
text=path.read_text()
if '% IV22c-FirstInConception' not in text:
    at=text.index(r'\Needspace{8\baselineskip}\subsection*{命題23}')
    path.write_text(text[:at]+r'''% IV22c-FirstInConception
\Needspace{8\baselineskip}
\textbf{構想上の先行性を加えた場合}\par
作用範囲の包含とは別に、徳の基礎の候補どうしの先行関係を $P\prec_h Q$ と書く。$C_h$ は自己保存の努力の作用範囲、$\operatorname{Basis}_h(P)$ は上の補証で定めた候補条件である。ここでは二つの条件を補う。一方が先立てば逆向きには先立たないこと（\hyperlink{SB-IV-22cp1}{SB-IV-22cp1}）、候補の作用が他方の作用を真に含むとき広い方が先立つこと（\hyperlink{SB-IV-22cp2}{SB-IV-22cp2}）である。どの二候補も比較できるとは仮定しない。
\begin{equation*}\begin{aligned}
 &\mathrm{FiniteDeterminate}(h)\to
   \bigl[\forall P\,(\operatorname{Basis}_h(P)\to\neg(P\prec_h C_h))\bigr]\\
 &\quad\land\bigl[\forall P\,((\operatorname{Basis}_h(P)\land
   \forall Q\,(\operatorname{Basis}_h(Q)\to\neg(Q\prec_h P)))\to P=C_h)\bigr].
\end{aligned}\end{equation*}
\textbf{式と推論}\quad $C_h$ と異なる候補は、上の補証により $C_h$ に真に含まれる。ゆえに $C_h$ がその候補に先立つ。逆にその候補が $C_h$ に先立つことはない。$C_h$ が自分自身に先立つことも、同じ逆向きの排除で不可能である。したがって、先立つものを持たない候補は $C_h$ だけである。\par
\textbf{論証の判定}\quad 真包含を先行関係に選べば、二条件を満たす具体例になる。ただし、原文が真包含による先行関係を採っていたという結論ではない。\par
\Needspace{5\baselineskip}\textbf{照合用Leanコード}\par
{\footnotesize\texttt{\detokenize{PracticalConsequences.lean / IV22cFirstInConception}}}\par
{\footnotesize\texttt{\detokenize{PracticalConsequences.lean / foundationOrderByCoverage}}}\par

'''+text[at:])

path=root/'IV'/files['IV']
text=path.read_text()
for decl, anchor in [
    ('IV24OriginSplit','ThroughIVVirtue.IV24 / ThroughIVAgency.IV24FromIdea'),
    ('IV26FromRegisteredPremises','ThroughIVAgency.IV26RationalEffort / ThroughIVVirtue.IV26'),
    ('IV27AtDerivedTarget','ThroughIVAgency.IV27 / IV27Positive')]:
    label='ScopedRationalEffort.lean / '+decl
    if label not in text:
        code=r'{\footnotesize\texttt{\detokenize{'+anchor+r'}}}\par'
        assert text.count(code)==1
        text=text.replace(code,code+'\n'+r'{\footnotesize\texttt{\detokenize{'+label+r'}}}\par')

label='HighestCognition.lean / IV28OrdersForSameTargets'
if label not in text:
    code=r'{\footnotesize\texttt{\detokenize{ThroughIVAgency.IV28}}}\par'
    assert text.count(code)==1
    text=text.replace(code,code+'\n'+r'{\footnotesize\texttt{\detokenize{'+label+r'}}}\par')

label='ScopedRationalEffort.lean / IV28ScopedCognitiveAndAct'
if label not in text:
    code=r'{\footnotesize\texttt{\detokenize{HighestCognition.lean / IV28OrdersForSameTargets}}}\par'
    assert text.count(code)==1
    text=text.replace(code,code+'\n'+r'{\footnotesize\texttt{\detokenize{'+label+r'}}}\par')

label='OperativeCommonAttribute.lean / IV30DestructiveBodyEpisode'
if label not in text:
    code=r'{\footnotesize\texttt{\detokenize{ThroughIVAgency.IV30}}}\par'
    assert text.count(code)==1
    text=text.replace(code,code+'\n'+r'{\footnotesize\texttt{\detokenize{'+label+r'}}}\par')

label='OperativeCommonAttribute.lean / IV31GoodFromWitnessedTransfer'
if label not in text:
    code=r'{\footnotesize\texttt{\detokenize{ThroughIVAgency.IV31}}}\par'
    assert text.count(code)==1
    text=text.replace(code,code+'\n'+r'{\footnotesize\texttt{\detokenize{'+label+r'}}}\par')

label='OperativeCommonAttribute.lean / IV31cGoodIffSomeCertifiedEpisode'
if label not in text:
    code=r'{\footnotesize\texttt{\detokenize{ThroughIVAgency.IV31c / EthicaPartIV.Extended.IV31cRanks}}}\par'
    assert text.count(code)==1
    text=text.replace(code,code+'\n'+r'{\footnotesize\texttt{\detokenize{'+label+r'}}}\par')

label='PassiveDisagreement.lean / IV32NoPositiveGroundAtPassiveEffect'
if label not in text:
    code=r'{\footnotesize\texttt{\detokenize{ThroughIVAgency.IV32}}}\par'
    assert text.count(code)==1
    text=text.replace(code,code+'\n'+r'{\footnotesize\texttt{\detokenize{'+label+r'}}}\par')

label='PassiveDisagreement.lean / IV33FromLocatedPassions'
if label not in text:
    code=r'{\footnotesize\texttt{\detokenize{ThroughIIIEmbodied.IV33}}}\par'
    assert text.count(code)==1
    extra=r'''
\Needspace{7\baselineskip}\textbf{受動を当の作用に結びつける別経路}\par
$L(h,x,b,o,t,i,e,d)$ は、人 $h$ の身体 $b$ に外物 $x$ から作用 $o$ への経路があり、時点 $t$ で当の観念 $i$ に由来する効果 $e$ に反応の向き $d$ が帰属する記録である。本人がその観念を知覚し、観念が十全でないことを含む。\par
\begin{equation*}
\inferrule{\text{第三部命題1}}
 {\mathrm{Human}(h)\quad E(h)\quad L(h,x,b,o,t,i,e,d)}
 {\mathrm{Suffers}(h,e)}
\end{equation*}
{\footnotesize\texttt{\detokenize{PassiveDisagreement.lean / IV33FromLocatedPassions}}}\par
'''
    text=text.replace(code,code+'\n'+extra)

label='PassionOpposition.lean / IV34ContrarietyAtBothDestructiveEpisodes'
if label not in text:
    code=r'{\footnotesize\texttt{\detokenize{ThroughIIIEmbodied.IV34BySimilarity}}}\par'
    assert text.count(code)==1
    extra=r'''
\Needspace{7\baselineskip}\textbf{二人の身体の作用を別々に確認する経路}\par
$D(h,b,c,o)$ は、人 $h$ の身体 $b$ に、身体 $c$ が実際の作用 $o$ を生じさせ、かつ $b$ を壊すという記録である。
\begin{equation*}
\inferrule{\text{命題30の身体に限った経路を両方向に適用}}
 {\mathrm{Exists}(b)\quad \mathrm{Exists}(c)\quad D(h,b,c,o)\quad D(k,c,b,p)}
 {\mathrm{Contraries}(c,b)\land\mathrm{Contraries}(b,c)}
\end{equation*}
共通モデルでは二人が同じ外物の影響を受け、二人に受動がある。それでも第二の人の身体112を壊す作用は外物116から来ており、第一の人の身体4からではない。上の二方向の記録は揃わない。類似が呼び起こす感情と、相手の身体から直接来る破壊的な作用は別である。\par
{\footnotesize\texttt{\detokenize{PassionOpposition.lean / IV34ContrarietyAtBothDestructiveEpisodes}}}\par
'''
    text=text.replace(code,code+'\n'+extra)

label='RationalAgreement.lean / IV35ReasonedDeedsAndScopedCounterpartGood'
if label not in text:
    code=r'{\footnotesize\texttt{\detokenize{ThroughIVAgency.IV35}}}\par'
    assert text.count(code)==1
    extra=r'''
\Needspace{8\baselineskip}\textbf{二人の理性的な行為と、相手にとっての善を別に示す経路}\par
$R(h,e,i)$ は、現実に存在する有限な人 $h$ が知覚した十全な観念 $i$ によって、効果 $e$ が生じるという記録である。 $\mathrm{BodilyWitness}(h,b,x,o)$ は、身体 $x$ が人 $h$ の身体 $b$ に作用 $o$ を生じさせるという記録である。
\begin{gather*}
\inferrule{\text{命題23・24}}
 {R(h,e,i)\quad R(k,f,i)}{\mathrm{Reason}(h,e)\land\mathrm{Reason}(k,f)}\\[.55em]
\inferrule{\text{命題31の限定経路}}
 {\mathrm{BodilyWitness}(h,b,x,o)\quad \text{有限性・保存への寄与・有用性の確知}}
 {\mathrm{Good}(h,x)}
\end{gather*}
人 $k$ が作用 $o$ において所産 $x$ を生むことと、同じ作用で $x$ が人 $h$ の身体に寄与することは、別の前提である。この経路は二人全体の一致を導かない。\par
共通モデルでは二人の理性的な行為がそれぞれ生じ、第二の人は思惟の所産103を生む。しかし、どの作用においても103は第一の人の身体に直接作用しない。このモデルで第一の人にとって善いのは自身の身体4であり、所産103が善に当たらないことは、命題31の系に対応する限定経路で確かめられる。\par
{\footnotesize\texttt{\detokenize{RationalAgreement.lean / IV35ReasonedDeedsAndScopedCounterpartGood}}}\par
'''
    text=text.replace(code,code+'\n'+extra)

label='ScopedCommonGood.lean / IV36GreatestIffDivineBearer'
if label not in text:
    code=r'{\footnotesize\texttt{\detokenize{ThroughIVAgency.IV36}}}\par'
    assert text.count(code)==1
    extra=r'''
\Needspace{8\baselineskip}\textbf{認識上の比較に限った最上位の判定}\par
$C(h,i)$ は、精神 $h$ が実在する十全な観念 $i$ を知覚することを表す。$\beta(i)$ は観念 $i$ の対象の担い手を指す。実体を指す観念を、それ以外の観念より上位に置く。この比較で $\mathrm{Top}(h,i)$ は、$i$ が候補であり、すべての候補が $i$ 以下であることを表す。
\begin{gather*}
\inferrule{\text{比較の定義と第一部命題7・14の系1}}
 {\mathrm{God}(g)\quad C(h,w)\quad \beta(w)=g}
 {\mathrm{Top}(h,i)\;\Longleftrightarrow\;[C(h,i)\land \beta(i)=g]}
\end{gather*}
最上位の候補は、神を対象とする既知の候補 $w$ 以上でなければならない。この比較でそれを満たすのは、実体を対象とする候補である。第一部の定理を適用すると、その実体は神に限られる。共通モデルの二人には、同じ神の存在と本質をそれぞれ表す二つの異なる最上位の観念がある。有限な身体4の本質を表す観念は一人だけが知覚するので、最上位の候補集合が一致しても認識範囲全体は一致しない。\par
{\footnotesize\texttt{\detokenize{ScopedCommonGood.lean / IV36GreatestIffDivineBearer}}}\par
'''
    text=text.replace(code,code+'\n'+extra)

label='RationalConcern.lean / IV37SharedCognitivePlanIff'
if label not in text:
    code=r'{\footnotesize\texttt{\detokenize{ThroughIVAgency.IV37}}}\par'
    assert text.count(code)==1
    extra=r'''
\Needspace{8\baselineskip}\textbf{認識を共有できることと、相手にそれを望むこと}\par
$P(h,k,i)$ を、人 $h$ が相手 $k$ に観念 $i$ への接近を望むという、別に指定された計画とする。$S_P(h,k,i)$ は、その観念が二人の最上位の候補であり、かつ当の相手と観念が計画に指定されていることをいう。
\begin{equation*}
\inferrule{\text{命題36の認識に限った経路}}
 {\mathrm{God}(g)\quad C(h,u)\quad C(k,v)\quad \beta(u)=\beta(v)=g}
 {S_P(h,k,i)\;\Longleftrightarrow\;[C(h,i)\land C(k,i)\land\beta(i)=g\land P(h,k,i)]}
\end{equation*}
$C$ と $\beta$ は命題36の限定経路と同じ。計画 $P$ はここでは導かない。二人の理性的な行為も、二人に共通の最上位の観念も固定したまま、相手に神の存在の観念を望む計画と、本質の観念を望む計画を区別できる。一方が他方を含むとは限らず、相手のための計画が自分を受け手にするわけでもない。これは観念を個別に指定する読みであり、原文の善そのものを二つに分ける話ではない。\par
{\footnotesize\texttt{\detokenize{RationalConcern.lean / IV37SharedCognitivePlanIff}}}\par
'''
    text=text.replace(code,code+'\n'+extra)

label='BodilyAptitude.lean / IV38InputIdeaRosterInclusion'
if label not in text:
    code=r'{\footnotesize\texttt{\detokenize{ThroughIVAgency.IV38}}}\par'
    assert text.count(code)==1
    extra=r'''
\Needspace{8\baselineskip}\textbf{新しい身体作用は、新しい観念を一つ増やすとは限らない}\par
$\mathcal I_A(h,b,s)$ を、比較水準 $s$ で身体 $b$ が受けられる作用を表し、かつ人 $h$ が知覚する観念の集合とする。
\begin{equation*}
\inferrule{\text{拡大の定義のうち、入力を保つ条件}}
 {\mathrm{Broadens}_A(b,\ell,u)}
 {\mathcal I_A(h,b,\ell)\subseteq\mathcal I_A(h,b,u)}
\end{equation*}
共通モデルでは、比較対象に知覚できる作用を一つ加えても、この集合は観念8だけのまま変わらない。加えた作用を生じさせる外物108は、同じモデルの評価では害に当たる。ただし、ここで広がったのは比較に含めた作用の範囲であり、外物108が身体の能力を実際に広げたとする例ではない。作用の範囲、観念の数、理解への寄与は分けて判定する。\par
{\footnotesize\texttt{\detokenize{BodilyAptitude.lean / IV38InputIdeaRosterInclusion}}}\par
'''
    text=text.replace(code,code+'\n'+extra)

label='OrganizationalContinuity.lean / IV39NoStrictBroadeningWithSameOperations'
if label not in text:
    code=r'{\footnotesize\texttt{\detokenize{ThroughIVAgency.IV39}}}\par'
    assert text.count(code)==1
    extra=r'''
\Needspace{8\baselineskip}\textbf{形相の維持は、可能な作用の増加とは別である}\par
$\mathcal E_A(b,s)$ を、身体 $b$ が状態 $s$ で受けられる作用の集合、$\mathcal D_A(b,s)$ を、他に及ぼせる作用の集合とする。命題38でいう拡大には、少なくとも一つの新しい作用が必要である。
\begin{equation*}
\inferrule{\text{命題38の「新たな作用がある」という条件}}
 {\mathcal E_A(b,s)=\mathcal E_A(b,t)\quad\mathcal D_A(b,s)=\mathcal D_A(b,t)}
 {\neg\mathrm{Broadens}_A(b,s,t)}
\end{equation*}
構成部分108の内部で部材を交換しても、結びつきと比が保たれる場合がある。その比較で、受けられる作用と及ぼせる作用をそれぞれ同じと置けば、形相の維持と、作用が増えないことは両立する。これは作用の比較を指定したモデルであり、人体全体で実測した変化ではない。形相が保たれることと、任意の基準より能力が増すことを結ぶには、別の条件が要る。\par
{\footnotesize\texttt{\detokenize{OrganizationalContinuity.lean / IV39NoStrictBroadeningWithSameOperations}}}\par
'''
    text=text.replace(code,code+'\n'+extra)

label='CivicUsefulness.lean / IV40AtMembersDerivedTarget'
if label not in text:
    code=r'{\footnotesize\texttt{\detokenize{ThroughIVAgency.IV40}}}\par'
    assert text.count(code)==1
    extra=r'''
\Needspace{8\baselineskip}\textbf{共同体の成員について、どの善への寄与かを定める経路}\par
人 $h$ の所属は前提として保ち、当人が実際に使った観念から観念 $q$ を導く。その観念が指す当人の善を $y$ とする。
\begin{gather*}
\inferrule{\text{命題26・27の限定経路}}
 {\text{当の成員が使った十全な観念と導出}\quad\mathrm{Good}(h,y)\quad\mathrm{Target}(h,q,y)}
 {\mathrm{Understands}(h,q)\land\mathrm{Fosters}(h,y)}\\[.5em]
\inferrule{\text{同じ善に限る命題27の障害判定}}
 {\mathrm{Fosters}(h,y)\quad\mathrm{Blocks}(h,x,y)\quad\mathrm{KnowsBlock}(h,x,y)}
 {\mathrm{Impedes}(h,x)}
\end{gather*}
所属を指定しても、当人の善の対象は、その指定だけでは変わらない。共通モデルでは、人3が知る善の対象は身体4で、外物120は手段であってその善そのものではない。外物108は当の善を妨げると確かめられた場合に、当人の理解を妨げる。この検査は、所属を設定しただけで共同体の協調や不和が実証されたとするものではない。\par
{\footnotesize\texttt{\detokenize{CivicUsefulness.lean / IV40AtMembersDerivedTarget}}}\par
'''
    text=text.replace(code,code+'\n'+extra)

label='DirectValence.lean / IV41OperationLevelValenceAndWarrant'
if label not in text:
    code=r'{\footnotesize\texttt{\detokenize{ThroughIIIEmbodied.IV41}}}\par'
    assert text.count(code)==1
    extra=r'''
\Needspace{8\baselineskip}\textbf{当の身体作用の原因と、善悪の判定を分ける経路}\par
本人の身体 $b$ に実際に生じた作用 $o$ を固定する。作用を引き起こしたものを $x$、善悪の評価にかける対象を $e$ とする。
\begin{gather*}
\inferrule{\text{第一部公理4}}
 {\mathrm{Causes}(x,\mathrm{op}(b,o))}
 {\mathrm{DependsForKnowledge}(\mathrm{op}(b,o),x)}\\[.5em]
\inferrule{\text{本部命題8、同じ身体作用に限る}}
 {\text{当の変状の観念 }i\text{ とそれを意識する観念 }k}
 {\mathrm{Bad}(h,e)\;\Longleftrightarrow\;
 [\mathrm{Sad}(h,b,o,i)\land\mathrm{Aware}(h,i,k)\land\mathrm{Warrant}(h,e,o)]}
\end{gather*}
$\mathrm{Aware}$ は当の変状の意識、$\mathrm{Warrant}$ は当の対象を害と認める根拠を表す。善についても、喜びと有用性の根拠を用いる対応がある。同じ悲しみを保ったまま、その根拠を欠く場合は当の対象を悪と判定できない。共通モデルで、作用の原因が説明できても、それを表す観念8の対象が身体そのものの存在原因であるとは言えない。これを、身体の能力が実際に増減したという主張とも区別する。\par
{\footnotesize\texttt{\detokenize{DirectValence.lean / IV41OperationLevelValenceAndWarrant}}}\par
'''
    text=text.replace(code,code+'\n'+extra)

label='WholeBodyValence.lean / IV42MixedRangesIncomparable'
if label not in text:
    code=r'{\footnotesize\texttt{\detokenize{ThroughIIIEmbodied.IV42}}}\par'
    assert text.count(code)==1
    extra=r'''
\Needspace{8\baselineskip}\textbf{逆向きに広がらないことと、順向きに広がることは別である}\par
命題39と同じく $\mathcal E_A$ は受けられる作用の集合、$\mathcal D_A$ は及ぼせる作用の集合とする。
\begin{equation*}
\inferrule{\text{命題38の拡大には両方の集合の保持が必要}}
 {i\in\mathcal E_A(b,t)\setminus\mathcal E_A(b,s)\quad
  j\in\mathcal D_A(b,s)\setminus\mathcal D_A(b,t)}
 {\neg\mathrm{Broadens}_A(b,s,t)\land\neg\mathrm{Broadens}_A(b,t,s)}
\end{equation*}
共通モデルで確認した作用を二つの比較表に割り振る。一つの入力作用を残し、別の入力作用を加える一方、以前の出力作用を比較から外す。すると、どちら向きにも厳密な拡大ではない。「逆向きには広がらない」だけでは、順向きに広がるとはいえない。ここで比べているのは作用の組合せであり、身体全体の快活さや過剰の有無そのものではない。\par
{\footnotesize\texttt{\detokenize{WholeBodyValence.lean / IV42MixedRangesIncomparable}}}\par
'''
    text=text.replace(code,code+'\n'+extra)

label='LocalPleasure.lean / IV43PainWithNamedInput'
if label not in text:
    code=r'{\footnotesize\texttt{\detokenize{ThroughIVAgency.IV43Excess / IV43Pain}}}\par'
    assert text.count(code)==1
    extra=r'''
\Needspace{13\baselineskip}\textbf{痛みが抑えた受動と、回復した作用を別々に指定する}\par
$\mathrm{RecoversInput}(b,\ell,u,o)$ は、同じ身体 $b$ が以前の状態 $\ell$ では受けられなかった作用 $o$ を、比較先の状態 $u$ では受けられることをいう。
\begin{equation*}
\inferrule{\text{命題7・43と}\color{added}\text{回復の記録}}
 {\text{受動を抑える痛み }z\quad
  \text{同じ身体で }z\text{ が作用 }o\text{ を回復}}
 {\exists z\,[\mathrm{IndirectlyUseful}(w,h,z,e)\land
   \mathrm{RecoversInput}(b,\ell,u,o)]}
\end{equation*}
共通モデルで悲しみ52が現れ、別の受動5の強度が低下する比較でも、知覚できる入力作用の集合を固定すれば新たに回復する作用はない。この比較で悲しみ52が受動5を抑えた痛みだとは同定していない。受動を抑えることと、同じ痛みでどの作用が回復するかを示すことは別である。\par
{\footnotesize\texttt{\detokenize{LocalPleasure.lean / IV43PainWithNamedInput}}}\par
'''
    text=text.replace(code,code+'\n'+extra)

label='ExcessiveLoveDesire.lean / IV44RankOfNamedDesires'
if label not in text:
    code=r'{\footnotesize\texttt{\detokenize{ThroughIVAgency.IV44}}}\par'
    assert text.count(code)==1
    extra=r'''
\Needspace{11\baselineskip}\textbf{欲望の強さを比べるには、二つの欲望とその由来が要る}\par
同じ人と同じ場合を固定する。$\mathrm{From}(v,e)$ は欲望 $v$ が情動 $e$ から生じることを表す。$a(e)$ は情動の強さ、$d(v)$ は欲望の強さである。
\begin{equation*}
\inferrule{\text{第三部命題37と同じ尺度での対応}}
 {\mathrm{From}(v,e)\quad\mathrm{From}(u,f)\quad a(f)<a(e)}
 {d(u)<d(v)}
\end{equation*}
本命題のLean証明は、この比較を経てから、強い欲望が競合する欲望を妨げるという別の条件を使う。共通モデルでは、対象120に喜びと欲望が向く。同じ人が同じ時点に対象108へ喜びと悲しみの両方を抱いても、その対象に向く欲望は記録されていない。このため、どの対立関係を指定しても、対象の異なる第二の欲望をこの例から取り出すことはできない。\par
{\footnotesize\texttt{\detokenize{ExcessiveLoveDesire.lean / IV44RankOfNamedDesires}}}\par
'''
    text=text.replace(code,code+'\n'+extra)

label='HostileAim.lean / IV45c2AtNamedObstruction'
if label not in text:
    code=r'{\footnotesize\texttt{\detokenize{ThroughIIIEmbodied.IV45c2}}}\par'
    assert text.count(code)==1
    extra=r'''
\Needspace{11\baselineskip}\textbf{相手・意図・行為を区別した判定}\par
同じ対象 $a$ について、憎しみに由来する欲望と、相手 $k$ を妨げる意図とをそろえる。共同体で不正と判定する段階では、当の人が成員であることと、その対象に適用される規則が別に要る。
\begin{equation*}
\inferrule{\text{同じ意図を対象とする共同体の規則}}
 {\text{憎しみからの同じ意図}\quad\mathrm{CivicMember}(c,h)\quad\mathrm{Prohibits}(c,a)}
 {\mathrm{UnjustThere}(c,h,a)}
\end{equation*}
共通モデルの対象108は人ではない。人107が人3を妨げようとする意図を仮に指定し、その対象が人3の害であると確認しても、人107の身体から人3の身体への直接の作用はこの例では成立しない。評価される対象、意図の相手、実際に作用を生じさせたものは区別する。\par
{\footnotesize\texttt{\detokenize{HostileAim.lean / IV45c2AtNamedObstruction}}}\par
'''
    text=text.replace(code,code+'\n'+extra)

label='GenerousReply.lean / IV46LaterJoyAfterCessation'
if label not in text:
    code=r'{\footnotesize\texttt{\detokenize{ThroughIIIEmbodied.IV46 / IV46Relief}}}\par'
    assert text.count(code)==1
    extra=r'''
\Needspace{12\baselineskip}\textbf{応答しようとすることと、相手の情動が変わること}
\par
対象 $h$ について、人 $k$ の悲しみが先の時点 $s$ にあり、後の時点 $t$ にはなく、同じ対象への喜びが後から生じることを $\mathrm{Relief}(k,h,s,t)$ と書く。
\begin{equation*}
\inferrule{\text{第三部命題44の同じ対象に限った経路}}
 {s\preceq t\quad s\ne t\quad\mathrm{Sad}(k,h,s)\quad\neg\mathrm{Sad}(k,h,t)\quad
   \text{後の喜びを同じ対象 }h\text{ に帰属}}
 {\mathrm{Relief}(k,h,s,t)}
\end{equation*}
共通モデルで対象108への喜びと悲しみが記録されるのは同じ時点である。その前の悲しみと後の喜びからなる順序はなく、応答を試みると仮定しても、この時間順序は得られない。善意の応答が実際に相手の情動を変えたと言うには、同じ相手についての別の記録が要る。\par
{\footnotesize\texttt{\detokenize{GenerousReply.lean / IV46LaterJoyAfterCessation}}}\par
'''
    text=text.replace(code,code+'\n'+extra)

label='MixedUncertainty.lean / IV47IndirectWithNamedInput'
if label not in text:
    code=r'{\footnotesize\texttt{\detokenize{ThroughIIIEmbodied.IV47 / ThroughIVAgency.IV47Indirect}}}\par'
    assert text.count(code)==1
    extra=r'''
\Needspace{12\baselineskip}\textbf{同じ恐れに間接的な益があるとき}
\par
過剰な快さ $e$ を抑える痛みを、出来事 $p$ に対する当の恐れとして同定する。その痛みが身体 $b$ のどの作用 $o$ を回復したかも、同じ事例で確かめる。
\begin{equation*}
\inferrule{\text{命題43の作用を指定した経路}}
 {\text{当の快さを抑えた痛みが恐れ }z\text{ であり、同じ痛みで作用 }o\text{ が回復}}
 {\exists z\,[\mathrm{Fear}(h,z,p,t)\land\mathrm{IndirectlyUseful}(w,h,z,e)
    \land\mathrm{RecoversInput}(b,\ell,u,o)]}
\end{equation*}
共通モデルでは、結果が未確定な対象120への未来像と、その対象への喜びがある。同時点の悲しみは別の対象108に向き、120に帰属する悲しみはない。だからこの例で未来の像と喜びが揃っても、同じ出来事への希望と恐れが揃ったとは判定しない。上の間接的な益も、恐れそれ自体の善さとは別である。\par
{\footnotesize\texttt{\detokenize{MixedUncertainty.lean / IV47IndirectWithNamedInput}}}\par
'''
    text=text.replace(code,code+'\n'+extra)

label='BiasedEsteem.lean / IV48NotReasonAtSameObjectMismatch'
if label not in text:
    code=r'{\footnotesize\texttt{\detokenize{ThroughIVAgency.IV48}}}\par'
    assert text.count(code)==1
    extra=r'''
\Needspace{11\baselineskip}\textbf{観念の不一致と、理解の妨げは別である}
\par
観念 $i$ が当の対象 $\mathrm{obj}(i)$ と一致しないことから言えるのは、その観念が真でなく、第二種の認識でもないことである。
\begin{equation*}
\inferrule{\text{第一部公理6、第二部命題41}}
 {\neg\mathrm{AgreesWith}(i,\mathrm{obj}(i))}
 {\neg\mathrm{True}(i)\land\neg K_2(h,i)}
\end{equation*}
共通モデルには、内容120を過大に評価したという記録がある。ただし、そのモデルの一致の述語では観念と対象の不一致を表せない。この記録をそのまま上の不一致の事例にはできない。また、当人の理解は保たれ、120はその妨げではない。理解の妨げと認められるのは、既に別の根拠が確認された対象108である。\par
{\footnotesize\texttt{\detokenize{BiasedEsteem.lean / IV48NotReasonAtSameObjectMismatch}}}\par
'''
    text=text.replace(code,code+'\n'+extra)
label='BiasedEsteem.lean / IV49AcceptsExactPresentedPraise'
if label not in text:
    code=r'{\footnotesize\texttt{\detokenize{ThroughIIIEmbodied.IV49Presented}}}\par'
    if code not in text:
        code=r'{\footnotesize\texttt{\detokenize{ThroughIIIEmbodied.IV49 / IV49Presented}}}\par'
    assert text.count(code)==1
    extra=r'''
\Needspace{12\baselineskip}\textbf{称賛を受け入れることと、評価が基準を超えること}
\par
相手 $k$ が褒めた内容を $u$、それを知って生じた喜びを $x$ として区別する。
\begin{equation*}
\inferrule{\text{第三部命題25の肯定と、同じ称賛の受容}}
 {\text{同じ人・内容・時点に対する称賛と肯定の経路}}
 {\mathrm{Joy}(h,x,t)\land\mathrm{AcceptsPraise}(h,k,u,t)}
\end{equation*}
共通モデルで評定を2に固定し、基準を1から2に替える。称賛を知って生じた喜び51と、称賛者108による内容120の受容はそのままだが、基準を超えるという判定は変わる。この比較は評定と基準の区別を示すもので、人の実際の価値を数値化するものではない。\par
{\footnotesize\texttt{\detokenize{BiasedEsteem.lean / IV49AcceptsExactPresentedPraise}}}\par
'''
    text=text.replace(code,code+'\n'+extra)
label='AidWithoutPity.lean / IV50RationalAidMotiveAtNamedEnd'
if label not in text:
    code=r'{\footnotesize\texttt{\detokenize{ThroughIIIEmbodied.IV50}}}\par'
    assert text.count(code)==1
    extra=r'''
\Needspace{12\baselineskip}\textbf{同情の有無と、相手の利益の実現を区別する}
\par
命題37を使う枝には、当の同情 $e$ を前提として置かない。相手 $k$ の苦境を和らげる善 $x$ を指定したうえで、その善を相手にも望むことから、理性的な動機が足りることを示す。
\begin{equation*}
\inferrule{\text{命題37と}\color{added}\text{当の援助の動機条件}}
 {\mathrm{WantsOther}(h,k,x)\quad\mathrm{ThisGoodRelieves}(k,x)}
 {\mathrm{SufficientRationalAidMotive}(h,k,x)}
\end{equation*}
共通モデルでは、人物3から人物107への計画に指定した観念を、107はすでに持っている。計画があっても新たな認識を得たことにはならない。贈与の記録に現れる対象120は、計画で指定した人物107ではない。動機、贈与の記録、利益の実現は別々に確かめる。\par
{\footnotesize\texttt{\detokenize{AidWithoutPity.lean / IV50RationalAidMotiveAtNamedEnd}}}\par
'''
    text=text.replace(code,code+'\n'+extra)
label='ActiveFavor.lean / IV51ActiveAtSameReasonEffect'
if label not in text:
    code=r'{\footnotesize\texttt{\detokenize{ThroughIIIEmbodied.IV51}}}\par'
    assert text.count(code)==1
    extra=r'''
\Needspace{12\baselineskip}\textbf{好意が成立することと、その喜びの原因}
\par
好意を持つ人 $h$ は、受け手 $r$ を助けた人 $k$ に喜び $e$ を帰す。喜びを援助者に帰すことと、当の喜びが十全な観念から生じたことは別である。
\begin{equation*}
\inferrule{\text{第二部命題41・第三部命題1}}
 {i\text{ は第二種の認識}\quad i\text{ が当の }e\text{ を生む}}
 {\mathrm{Acts}(h,e)\land\mathrm{True}(i)}
\end{equation*}
共通モデルでは観察者3、援助者として挙げられる108、受け手107を分ける。指定された援助の成立を仮定すると喜び51は定義上の好意になるが、それでも51を生んだ観念はない。この実例は、第三部命題59を逆向きに使えないことを具体化する。\par
{\footnotesize\texttt{\detokenize{ActiveFavor.lean / IV51ActiveAtSameReasonEffect}}}\par
'''
    text=text.replace(code,code+'\n'+extra)
label='RationalSelfSatisfaction.lean / IV52TopRequiresRationalOrigin'
if label not in text:
    code=r'{\footnotesize\texttt{\detokenize{ThroughIIIEmbodied.IV52}}}\par'
    assert text.count(code)==1
    extra=r'''
\Needspace{12\baselineskip}\textbf{最高位の由来と、最高位の一意性}
\par
理性的な自己観想から生じる自己満足を $x$ とする。最高位の候補 $y$ が理性から生じないと仮定すると、比較の補完条件によって $x$ は $y$ より強い。これは $y$ がすべての候補以上であることと両立しない。
\begin{equation*}
\inferrule{\text{第三部命題53の比較と}\color{added}\text{非理性的な候補との差}}
 {\mathrm{Top}_t(h,y)\quad\mathrm{Content}_t(h,y)\quad\neg\mathrm{Reason}_t(h,y)}
 {\bot}
\end{equation*}
したがって最高位のものは理性に由来するが、同じ順位の理性的な自己満足が一つだけとはいえない。共通モデルの人物3には自己認識と喜び51がある。だがその喜びに対応する観念の因果経路はなく、同じ時点に別の喜びもない。ここでは順位や同順位を実例で確認したのではない。\par
{\footnotesize\texttt{\detokenize{RationalSelfSatisfaction.lean / IV52TopRequiresRationalOrigin}}}\par
'''
    text=text.replace(code,code+'\n'+extra)
label='SelfLimitationAffects.lean / noVirtueOrReasonInThisSadEffect'
if label not in text:
    code53=r'{\footnotesize\texttt{\detokenize{ThroughIIIEmbodied.IV53}}}\par'
    code54=r'{\footnotesize\texttt{\detokenize{ThroughIIIEmbodied.IV54}}}\par'
    assert text.count(code53)==text.count(code54)==1
    extra53=r'''
\Needspace{12\baselineskip}\textbf{理性を否定するのは、同じ悲しみについてだけ}
\par
当の悲しみが理性から生じたなら、その作用は能動である。能動に属する感情を喜びか欲望に限る第三部命題59と両立しない。この議論は、別の作用について同じ人が理性的であることを妨げない。
\begin{equation*}
\inferrule{\text{第三部命題59と}\color{added}\text{理性に由来する当の作用は能動}}
 {\mathrm{Sad}_t(h,x)\quad\mathrm{ReasonDirects}(h,x)}
 {\bot}
\end{equation*}
共通モデルでは人物3に理性的な作用106と悲しみ52があり、52に観念の因果経路はない。悲しみ52が自己の無力から生じたことまでは確認できない。\par
{\footnotesize\texttt{\detokenize{SelfLimitationAffects.lean / noVirtueOrReasonInThisSadEffect}}}\par
'''
    extra54=r'''
\Needspace{6\baselineskip}\textbf{先にめざした行為と、後で悲しむ行為}
\par
同じ人物が先にめざしたのは105であって、贈与106ではない。後の悲しみ52があることから、105への欲望が106を生んだとはいえない。後悔の定義が必要とする「自由に決めたと思うこと」も、それらの記録からは得られない。\par
'''
    text=text.replace(code53,code53+'\n'+extra53).replace(code54,code54+'\n'+extra54)
label='DistortedSelfKnowledge.lean / IV56ReflectsBasisOfVirtuousEffect'
if label not in text:
    code=r'{\footnotesize\texttt{\detokenize{ThroughIIIEmbodied.IV56}}}\par'
    assert text.count(code)==1
    extra=r'''
\Needspace{12\baselineskip}\textbf{自己評価の偏りと、当の行為の根拠}
\par
命題22の系と命題24は、徳ある当の作用に自己保存の努力と理性的由来を認める。その作用を生んだ観念を反省して、同じ作用の根拠を認識するところまでが、この枝の条件である。無知の順位を使うのは、この認識と矛盾すると論じる段階からである。
\begin{equation*}
\inferrule{\text{命題22の系・命題24・第二部命題43と}\color{added}\text{同じ作用の反省}}
 {\mathrm{Virtue}(h,e)}
 {\mathrm{KnowsBasisInThisAct}(h,e)}
\end{equation*}
共通モデルで評定を固定して比較基準を変えると、人物3の自己評価が過大かどうかは変わる。変状を通じた自己認識と徳ある作用106、その作用を生んだ観念は変わらない。命題55のいう自己評価の偏りの最大性までは示していない。\par
{\footnotesize\texttt{\detokenize{DistortedSelfKnowledge.lean / IV56ReflectsBasisOfVirtuousEffect}}}\par
'''
    text=text.replace(code,code+'\n'+extra)
label='PraiseAndCompany.lean / IV58GloryForNamedRationalDeed'
if label not in text:
    code57=r'{\footnotesize\texttt{\detokenize{ThroughIIIEmbodied.IV57}}}\par'
    code58=r'{\footnotesize\texttt{\detokenize{ThroughIIIEmbodied.IV58}}}\par'
    assert text.count(code57)==text.count(code58)==1
    extra57=r'''
\Needspace{5\baselineskip}\textbf{称賛の相手と、称賛された内容}
\par
共通モデルで人物3は、相手108の示した内容120を自分に当てはめる。それと同時に108に帰する悲しみがある。これらの記録から、108の評価が正しいことも、本人がそれを拒んだことも出ない。\par
'''
    extra58=r'''
\Needspace{12\baselineskip}\textbf{同じ行為への称賛と、称賛を想像する喜び}
\par
理性的な友愛の行為 $e$ と、それが称賛されると想像して生じる喜び $x$ を分ける。形式化では $x$ が同じ行為 $e$ についての喜びであることを要求するが、$x$ と $e$ を同一視しない。
\begin{equation*}
\inferrule{\color{added}\text{当の行為への称賛を想像し、そこから喜ぶ}}
 {\mathrm{ReasonDirects}(h,e)\quad\mathrm{ChoosesFriendship}_t(h,e)}
 {\exists x\,\mathrm{Glory}_t(h,e,x)}
\end{equation*}
共通モデルの称賛内容120は理性的な行為106を指していない。喜び51も、106を生んだ観念の作用ではない。理性的な行為と称賛の喜びが並存するだけでは、同じ行為への称賛を想像したことにはならない。\par
{\footnotesize\texttt{\detokenize{PraiseAndCompany.lean / IV58GloryForNamedRationalDeed}}}\par
'''
    text=text.replace(code57,code57+'\n'+extra57).replace(code58,code58+'\n'+extra58)
label='ScopeOfDesire.lean / IV60OmittedProperPart'
if label not in text:
    code59=r'{\footnotesize\texttt{\detokenize{ThroughIIIEmbodied.IV59}}}\par'
    code60=r'{\footnotesize\texttt{\detokenize{ThroughIIIEmbodied.IV60}}}\par'
    assert text.count(code59)==text.count(code60)==1
    extra59=r'''
\Needspace{6\baselineskip}\textbf{同じ観念で捉えることと、同じ身体の動作であること}
\par
共通モデルでは人物3が同じ観念で、身体4の二つの異なる動作を捉えている。観念が同じでも動作は同じとは限らない。本命題が要求するのは、受動に導かれた動作を、同じ動作のまま、当の受動なしに実行できる経路である。\par
'''
    extra60=r'''
\Needspace{11\baselineskip}\textbf{何が考慮から外れたかを示す}
\par
身体 $b$ の部分 $p$ の状態を保つことだけでは、他の部分が無視されたとはいえない。この推論では、同じ身体の別の部分 $q$ が、当の欲望の考慮から外れるという条件を置く。
\begin{equation*}
\inferrule{\color{added}\text{同じ欲望が別の部分の効用を考慮しない}}
 {\text{部分 }p\text{ の状態を保つ}\quad\text{欲望 }d\text{ は当の感情に由来する}}
 {\exists q\,\bigl(\mathrm{ProperPart}(q,b)\land q\ne p\land
       \neg\mathrm{AccountsFor}_t(h,d,q)\bigr)}
\end{equation*}
共通モデルでは身体4の部分108と112を区別できる。108だけを選べば112を取りこぼすが、その選択が実際に当の欲望の考慮を表すとは仮定していない。\par
{\footnotesize\texttt{\detokenize{ScopeOfDesire.lean / IV60OmittedProperPart}}}\par
'''
    text=text.replace(code59,code59+'\n'+extra59).replace(code60,code60+'\n'+extra60)
label='RationalTimeAndFear.lean / IV62ProfileWithoutTemporalLabel'
if label not in text:
    code61=r'{\footnotesize\texttt{\detokenize{ThroughIIIEmbodied.IV61}}}\par'
    code62=r'{\footnotesize\texttt{\detokenize{ThroughIIConstitution.IV62}}}\par'
    assert text.count(code61)==text.count(code62)==1
    extra61=r'''
\Needspace{7\baselineskip}\textbf{何を自分の力で実行できるのか}
\par
実行できると示すのは、十全な観念に由来する当の欲望が、当の目的に向けて求める動作である。共通モデルでは、理性的な作用106が自己保存に資することと、欲望が120に向かうことは確かめられる。しかし106自体をその時点の欲望とはみなせない。\par
{\footnotesize\texttt{\detokenize{ScopeOfDesire.lean / IV61ExecutableForNamedAdequateDesire}}}\par
'''
    extra62=r'''
\Needspace{11\baselineskip}\textbf{時の指定を使わずに得る性質}
\par
対象の存在を捉える観念 $i$ が第二種である場合、真理・確実性・十全性・永遠性の相のもとでの把握を導く枝は、観念の時の指定に依存しない。
\begin{equation*}
\inferrule{\text{第二部命題44の系2・命題43と認識の補完条件}}
 {\text{当の存在についての第二種の認識と、同じ観念の条件}}
 {\mathrm{Aspect}(h,x,i)\land\mathrm{True}(i)\land\mathrm{Certain}(h,i)\land\mathrm{Adequate}(i)}
\end{equation*}
共通モデルの別々の二つの観念は、十全性によって同じ内在的標識を持つ。両者が同一の観念になるわけではなく、同じ存在を違う時点に観じた事例としてこの二つを使うこともできない。\par
{\footnotesize\texttt{\detokenize{RationalTimeAndFear.lean / IV62ProfileWithoutTemporalLabel}}}\par
'''
    text=text.replace(code61,code61+'\n'+extra61).replace(code62,code62+'\n'+extra62)
label='AwarenessAndChoice.lean / IV64WithExactPassiveWitness'
if label not in text:
    code63=r'{\footnotesize\texttt{\detokenize{ThroughIIIEmbodied.IV63}}}\par'
    code64=r'{\footnotesize\texttt{\detokenize{ThroughIIIAgency.IV64}}}\par'
    assert text.count(code63)==text.count(code64)==1
    extra63=r'''
\Needspace{7\baselineskip}\textbf{同じ善を選んでも、動機は同じとは限らない}
\par
命題53・54と同じく、理性に由来しないと結論する対象は悲しみそのものに限る。恐れで善を選んだことと、理性で善を選んだ結果として害を避けたことは別であり、選択が同じだけではどちらの動機かは決まらない。\par
{\footnotesize\texttt{\detokenize{SelfLimitationAffects.lean / noVirtueOrReasonInThisSadEffect}}}\par
'''
    extra64=r'''
\Needspace{12\baselineskip}\textbf{当の受動をもたらした観念を特定する}
\par
命題8で得た観念 $i$ が、同じ場面の受動的な作用 $d$ をもたらすことを補完前提で結びつける。$i$ が十全なら第三部命題1により $d$ は能動になるため、ここでは $i$ の十全性を退ける。
\begin{equation*}
\inferrule{\text{第三部命題1と、同じ作用の能動・受動の排他}}
 {\mathrm{ViaIdea}(h,i,d)\quad\mathrm{Passion}(h,d)}
 {\neg\mathrm{Adequate}(i)}
\end{equation*}
この判定は本人の別の観念には及ばない。共通モデルでは、障害を捉える十全でない観念と、別に作用106を生む十全な観念が同じ人のうちにあり、後者が悲しみ52をもたらしたわけではない。\par
{\footnotesize\texttt{\detokenize{AwarenessAndChoice.lean / IV64WithExactPassiveWitness}}}\par
'''
    text=text.replace(code63,code63+'\n'+extra63).replace(code64,code64+'\n'+extra64)
label='ChoiceAcrossTime.lean / IV66MatchedOptionComparison'
if label not in text:
    code65=r'{\footnotesize\texttt{\detokenize{FeasibleChoiceOrder.IV65}}}\par'
    code66=r'{\footnotesize\texttt{\detokenize{ThroughIIConstitution.IV66}}}\par'
    assert text.count(code65)==text.count(code66)==1
    extra65=r'''
\Needspace{6\baselineskip}\textbf{実行可能なことと、どちらがよいか}
\par
二案とも実行できることから、どちらを選ぶべきかは決まらない。命題65は、費用や帰結を含めて比較し、一方が他方よりよいと判断した場合に、その案を優先する経路を示す。\par
'''
    extra66=r'''
\Needspace{12\baselineskip}\textbf{時が変わっても比較を維持するための条件}
\par
命題62から得た認識の性質に加え、同じ選択肢の時を変えても比較の順序が保存されることを、別の条件として用いる。未来に置く選択肢が比較のどちら側に来るかで、使う条件は異なる。
\begin{equation*}
\inferrule{\text{命題65と}\color{added}\text{同じ選択肢の比較順序の保存}}
 {p_{\mathrm{今}}\succ q_{\mathrm{今}}\quad
  \text{時を変えた }p\text{ と }q\text{ はともに実行可能}}
 {\mathrm{Prefers}(h,p_{\mathrm{未来}},q_{\mathrm{今}})}
\end{equation*}
共通モデルで二案の実行可能性を固定し、比較規約を二通り置いた。現在同士ではどちらの規約も同じ案を選ぶが、片方を未来に置くと一方の規約だけ選好が反転する。これは順序を移す条件の役割を示す比較であり、時間だけで価値が変わるという主張ではない。\par
{\footnotesize\texttt{\detokenize{ChoiceAcrossTime.lean / IV66MatchedOptionComparison}}}\par
'''
    text=text.replace(code65,code65+'\n'+extra65).replace(code66,code66+'\n'+extra66)
label='FreeLifeAndAdequacy.lean / IV67NoFearAsThisMotive'
if label not in text:
    code67=r'{\footnotesize\texttt{\detokenize{ThroughIIIEmbodied.IV67}}}\par'
    code68=r'{\footnotesize\texttt{\detokenize{ThroughIIIAgency.IV68s}}}\par'
    assert text.count(code67)==text.count(code68)==1
    extra67=r'''
\Needspace{9\baselineskip}\textbf{死を考えることと、死の恐れを動機にすること}
\par
命題63の適用で退けるのは、特定の死についての恐れが当の善を選ぶ動機であることだ。死を観念の対象にすることを禁じるわけではない。生の善を直接に求め、結果として害を避ける経路は別に示す。
\par
{\footnotesize\texttt{\detokenize{FreeLifeAndAdequacy.lean / IV67NoFearAsThisMotive}}}\par
'''
    extra68=r'''
\Needspace{7\baselineskip}\textbf{一つの理性的な働きと、生まれながらの完全な自由}
\par
共通モデルの人物3には、生を保つ欲望と理性的な作用106がある。同じ人には十全でない観念があり、自分の外にその存続を終わらせうる原因もある。理性的に働けることを、すべての観念が十全であることや、外から何も受けないことと取り違えてはならない。\par
'''
    text=text.replace(code67,code67+'\n'+extra67).replace(code68,code68+'\n'+extra68)
label='CourageAndGifts.lean / IV69CounteraffectInNamedCase'
if label not in text:
    code69=r'{\footnotesize\texttt{\detokenize{ThroughIIIAgency.IV69}}}\par'
    code70=r'{\footnotesize\texttt{\detokenize{ThroughIIIEmbodied.IV70}}}\par'
    assert text.count(code69)==text.count(code70)==1
    extra69=r'''
\Needspace{10\baselineskip}\textbf{同じ強さでも、同じ抑え方になるとは限らない}
\par
命題7を無謀と恐れのそれぞれに適用し、それぞれの感情に対立する、より強い感情を得る。二つの場合で強さの閾値が等しいとしても、実際に働く感情まで同一とは限らない。
\begin{equation*}
\inferrule{\text{命題7：当の作用を抑える感情}}
 {\text{同じ場合 }w\text{ で当の受動 }a\text{ が抑えられる}}
 {\exists x\,(\mathrm{Opposite}_w(h,x,a)\land\mathrm{Stronger}_w(h,x,a))}
\end{equation*}
共通モデルでは強さの比較を固定しても、対抗作用が結びついている場合だけ抑止が起こる。これは実際の勇気の測定ではない。\par
{\footnotesize\texttt{\detokenize{CourageAndGifts.lean / IV69CounteraffectInNamedCase}}}\par
'''
    extra70=r'''
\Needspace{7\baselineskip}\textbf{善意で与えることと、感謝を期待すること}
\par
共通モデルの贈与は好意を動機とし、しかも贈り手は感謝を期待する。感謝への期待だけでは、贈与した理由も、受け手が負担を負うかどうかも決まらない。この贈与の相手120はモデル内の二人の人物に含まれず、二人の実際のやりとりを示す例にもならない。\par
'''
    text=text.replace(code69,code69+'\n'+extra69).replace(code70,code70+'\n'+extra70)
label='FriendshipAndFidelity.lean / IV71MaximumAmongComparablePairsRequiresTwoFree'
if label not in text:
    code71=r'{\footnotesize\texttt{\detokenize{ThroughIVAgency.IV71}}}\par'
    code72=r'{\footnotesize\texttt{\detokenize{ThroughIVAgency.IV72}}}\par'
    assert text.count(code71)==text.count(code72)==1
    extra71=r'''
\Needspace{11\baselineskip}\textbf{互いの善を願うことと、感謝の最大性}
\par
命題37は相手の善を願うことを支える。最大の感謝を示す組が自由な二人に限られる、と逆向きに結論するために、自由でない者を含む比較対象の組にはそれを上回る組があると仮定する。
\begin{equation*}
\inferrule{\color{added}\text{自由でない者を含む場合には上回る組がある}}
 {\text{比較対象の組 }(p,q)\quad\mathrm{MaximalGratitude}(p,q)}
 {\mathrm{Free}(p)\land\mathrm{Free}(q)}
\end{equation*}
共通モデルを二人に広げても、二人に理性的な働きがあるだけでは、互いに恩恵を与えたという記録は得られない。\par
{\footnotesize\texttt{\detokenize{FriendshipAndFidelity.lean / IV71MaximumAmongComparablePairsRequiresTwoFree}}}\par
'''
    extra72=r'''
\Needspace{6\baselineskip}\textbf{観念の真理と、約束に対する誠実さ}
\par
真なる観念があることは、当の相手と約束したことや、その約束を誠実に守ったことを示さない。ここでの判定は、同じ約束と同じ行為についてなされる。\par
'''
    text=text.replace(code71,code71+'\n'+extra71).replace(code72,code72+'\n'+extra72)
text=text.replace('相互の感謝が最大といえるのは、ほかに比較できる組があり、自由でない者を含む組ならそれを上回る組があると仮定した場合である。','最大の感謝を示す組が自由な二人に限られる、と逆向きに結論するために、自由でない者を含む比較対象の組にはそれを上回る組があると仮定する。')
label='FreedomWithOthers.lean / IV73RationalParticipationWithoutFear'
if label not in text:
    code=r'{\footnotesize\texttt{\detokenize{ThroughIIIEmbodied.IV73}}}\par'
    assert text.count(code)==1
    extra=r'''
\Needspace{11\baselineskip}\textbf{理性的に参加することと、選択肢が増えること}
\par
同じ取り決めへの参加が理性によることを先に示す。命題63を用いて、当の恐れがこの参加の動機であることを退ける。これだけでは選択肢は増えない。孤立時に可能な行為をすべて保ち、さらに一つ可能にするという二条件を別に用いる。
\begin{equation*}
\inferrule{\color{added}\text{同じ人の選択肢の保存と拡張}}
 {\text{孤立時の全選択肢を保つ}\quad
  \text{共同の場に新たな選択肢がある}}
 {\mathrm{WiderPracticalFreedom}(h)}
\end{equation*}
共通モデルでは身体の動作の候補表を広げられるが、外的な手段があるというだけでは、共同で暮らす場合を表す新しい比較事例は得られない。\par
{\footnotesize\texttt{\detokenize{FreedomWithOthers.lean / IV73RationalParticipationWithoutFear}}}\par
'''
    text=text.replace(code,code+'\n'+extra)
path.write_text(text)


path=here/'translation-source/V/Ethica-Part-V-JA-Reading.tex'
text=path.read_text()
label='AffectOrderAndDetachment.lean / V01ScopedOrderTransport'
if label not in text:
    code1=r'{\footnotesize\texttt{\detokenize{ThroughII.V01}}}\par'
    code2=r'{\footnotesize\texttt{\detokenize{ThroughIIIEmbodied.V02}}}\par'
    assert text.count(code1)==text.count(code2)==1
    extra1=r'''
\Needspace{9\baselineskip}\textbf{二つの観念を実際に捉えているか}
\par
第二部命題7によって存在についての因果順序を対応づける。その対応を、ある人が実際に捉える二つの観念の順序として読むには、両方の観念がその人に捉えられていることが別に必要である。共通モデルの第二の人物にも身体についての因果の辺はあるが、その両端の観念をともに捉えてはいない。\par
{\footnotesize\texttt{\detokenize{AffectOrderAndDetachment.lean / V01ScopedOrderTransport}}}\par
'''
    extra2=r'''
\Needspace{7\baselineskip}\textbf{原因から注意をそらしても、喜びは残りうる}
\par
共通モデルでは時点と外的原因への帰属を固定し、当の原因を考えているかだけを切り替えた。その原因についての動揺を表す条件は変わるが、喜びも、当の原因に喜びを帰しているという記録も残る。原因を考えないことは、帰属そのものを解消するという命題2の主経路とは異なる。\par
'''
    text=text.replace(code1,code1+'\n'+extra1).replace(code2,code2+'\n'+extra2)
path.write_text(text)


path=here/'translation-source/V/Ethica-Part-V-JA-Reading.tex'
text=path.read_text()
label='ScopedAffectRegulation.lean / V03SameEffectConversionExcludesRetainedPassivity'
if label not in text:
    code3=r'{\footnotesize\texttt{\detokenize{ThroughIIIAgency.V03}}}\par'
    code4=r'{\footnotesize\texttt{\detokenize{ThroughIIConstitution.V04}}}\par'
    assert text.count(code3)==text.count(code4)==1
    extra3=r'''
\Needspace{9\baselineskip}\textbf{同じ作用の原因を取り替えることはできるか}
\par
第三部命題1の範囲を固定するなら、すでに受動とされた作用に、同じ作用の原因として十全な観念を割り当て直すことはできない。その作用が能動でもあることになり、矛盾するからである。原文の「感情を精神だけに関係づけるかぎり」という限定と、後の別の能動が受動を抑える場合を区別する。\par
{\footnotesize\texttt{\detokenize{ScopedAffectRegulation.lean / V03SameEffectConversionExcludesRetainedPassivity}}}\par
'''
    extra4=r'''
\Needspace{7\baselineskip}\textbf{共通する面を知ることと、変状全体を知ること}
\par
共通モデルの二つの動作で、同じ共通部分については十全な観念が得られる。その観念は別の能動106を生むが、先の受動5を生む観念ではない。共通部分についての十全性から、もとの変状全体の十全な認識や、受動の弱まりは従わない。\par
'''
    text=text.replace(code3,code3+'\n'+extra3).replace(code4,code4+'\n'+extra4)
path.write_text(text)


path=here/'translation-source/V/Ethica-Part-V-JA-Reading.tex'
text=path.read_text()
label='CausalUnderstandingOfAffects.lean / V06LowerChargeAtSameTarget'
if label not in text:
    code5=r'{\footnotesize\texttt{\detokenize{ThroughIIIEmbodied.V05}}}\par'
    code6=r'{\footnotesize\texttt{\detokenize{ThroughIIIEmbodied.V06}}}\par'
    assert text.count(code5)==text.count(code6)==1
    extra5=r'''
\Needspace{7\baselineskip}\textbf{同じ喜びについて原因の捉え方を比べる}
\par
共通モデルでは喜び51とその対象120を固定し、単に思い浮かべる場合と、必然的・可能的・偶然的と捉える場合を比べる。ここでの比較は同じ感情についてのものであり、対象そのものの必然性や偶然性をこの比較から判定するわけではない。\par
'''
    extra6=r'''
\Needspace{9\baselineskip}\textbf{原因の系列があることと、その系列を知っていること}
\par
第一部命題28・29は当の対象の原因の系列と決定を与える。その決定を本人が理解すること、そしてその理解が当の受動を弱めることは別条件である。モデルでは対象120の系列をたどれるが、人物3の知覚にはその一部が含まれず、当の外物の説明は完全ではない。\par
{\footnotesize\texttt{\detokenize{CausalUnderstandingOfAffects.lean / V06LowerChargeAtSameTarget}}}\par
'''
    text=text.replace(code5,code5+'\n'+extra5).replace(code6,code6+'\n'+extra6)
path.write_text(text)


path=here/'translation-source/V/Ethica-Part-V-JA-Reading.tex'
text=path.read_text()
label='CausalUnderstandingOfAffects.lean / V07BlockedPresenceFromRepresentedTrace'
if label not in text:
    code7=r'{\footnotesize\texttt{\detokenize{ThroughIIIEmbodied.V07}}}\par'
    code8=r'{\footnotesize\texttt{\detokenize{ThroughIIIEmbodied.V08}}}\par'
    assert text.count(code7)==text.count(code8)==1
    extra7=r'''
\Needspace{8\baselineskip}\textbf{外にないものも、そこにあるように思い浮かぶ}
\par
第二部命題17でいう妨げがなければ、身体の痕跡からその対象を現前するものとして思い浮かべられる。ここでは、そのような現前をもたらす同じ痕跡について、対象が思い浮かべられないことを用いる。対象が外にないという事実だけでは足りない。\par
{\footnotesize\texttt{\detokenize{CausalUnderstandingOfAffects.lean / V07BlockedPresenceFromRepresentedTrace}}}\par
'''
    extra8=r'''
\Needspace{7\baselineskip}\textbf{同じ動作の原因と、当の喜びの原因}
\par
共通モデルでは108と120が同じ身体動作の原因に数えられる。それでも108を喜び51の作用因とはいえない。原因が一つ増えたという比較が当の感情の強さに届くには、それが当の感情の共同原因であり、増した力がその感情に及ぶという条件が要る。\par
'''
    text=text.replace(code7,code7+'\n'+extra7).replace(code8,code8+'\n'+extra8)
path.write_text(text)


path=here/'translation-source/V/Ethica-Part-V-JA-Reading.tex'
text=path.read_text()
label='CausalUnderstandingOfAffects.lean / V10AdequateDerivationWithNamedMentalOrder'
if label not in text:
    code9=r'{\footnotesize\texttt{\detokenize{ThroughIIIEmbodied.V09}}}\par'
    code10=r'{\footnotesize\texttt{\detokenize{ThroughIIConstitution.V10}}}\par'
    assert text.count(code9)==text.count(code10)==1
    extra9=r'''
\Needspace{7\baselineskip}\textbf{一つの感情の向け先を増やすこと}
\par
共通モデルでは喜びの総量を保ち、注意を向ける対象を増やす。新たに注意を向ける108は、もとの喜び51の作用因ではない。これは、命題8のように感情の共同原因が増す場合とは異なる。\par
'''
    extra10=r'''
\Needspace{9\baselineskip}\textbf{十全な導出と、身体の動作の区別}
\par
第二部命題40を使って、指定された前提から十全な結論の観念を得る。同じ前提と結論が思惟の順序を実現すること、そしてその順序に対応する身体の因果順序を特定することは、別々の段階である。共通モデルでは十全な導出が成立しても、身体で異なる二つの動作は同じ観念で捉えられる。\par
{\footnotesize\texttt{\detokenize{CausalUnderstandingOfAffects.lean / V10AdequateDerivationWithNamedMentalOrder}}}\par
'''
    text=text.replace(code9,code9+'\n'+extra9).replace(code10,code10+'\n'+extra10)
path.write_text(text)


path=here/'translation-source/V/Ethica-Part-V-JA-Reading.tex'
text=path.read_text()
label='CausalUnderstandingOfAffects.lean / V12BindingFromRecalledAdequateCue'
if label not in text:
    code11=r'{\footnotesize\texttt{\detokenize{ThroughIIIEmbodied.V11}}}\par'
    code12=r'{\footnotesize\texttt{\detokenize{ThroughIIConstitution.V12}}}\par'
    assert text.count(code11)==text.count(code12)==1
    extra11=r'''
\Needspace{7\baselineskip}\textbf{手がかりの数と、実際の想起の回数}
\par
数えるのは同じ範囲内で、互いに異なる時点に実際に生じた想起である。共通モデルでは対象108の想起が一時点に記録され、二時点の記録は作れない。手がかりが増えることだけでは、想起回数の増加を示せない。\par
'''
    extra12=r'''
\Needspace{8\baselineskip}\textbf{十全に知ることと、同時に思い浮かべること}
\par
手がかりを実際に想起し、同じ手がかりについての観念が十全だとしても、別の像と同時に思い浮かべることや、両者の結びつきが成立することは別の条件である。共通モデルでは想起と十全な観念が同じ人に成立するが、その観念は当の身体動作の像ではない。\par
{\footnotesize\texttt{\detokenize{CausalUnderstandingOfAffects.lean / V12BindingFromRecalledAdequateCue}}}\par
'''
    text=text.replace(code11,code11+'\n'+extra11).replace(code12,code12+'\n'+extra12)
path.write_text(text)
path=here/'translation-source/V/Ethica-Part-V-JA-Reading.tex'
text=path.read_text()
additions={
'V13':('V13RepeatedDateDoesNotExtend',r'''
\Needspace{7\baselineskip}\textbf{同じ時点をもう一度数えない}\par
第二部命題18により、実際に戻った手がかりから想起を得る。観察期間内でも、記録済みの時点は追加できない。共通モデルでは対象108を思い出した時点を一つ記録できるが、同じ時点を二度並べた記録は作れない。\par
'''),
'V14':('V14AdequateAspectAndDependence',r'''
\Needspace{8\baselineskip}\textbf{神を通じて捉えられることと、神へ関連づけること}\par
第一部命題15は現実に存在する項が神を通じて捉えられることを与え、第五部命題4は当の身体変状の側面について十全な観念を与える。その項がこの変状に属することを特定し、当人がこの観念によって変状を神へ関連づける一歩に補完前提を使う。\par
''')}
for main,(helper,extra) in additions.items():
    anchor=r'{\footnotesize\texttt{\detokenize{ThroughIIConstitution.'+main+r'}}}\par'
    label='CausalUnderstandingOfAffects.lean / '+helper
    if label not in text:
        assert text.count(anchor)==1,main
        text=text.replace(anchor,anchor+'\n'+extra+r'{\footnotesize\texttt{\detokenize{'+label+r'}}}\par'+'\n')
path.write_text(text)
path=here/'translation-source/V/Ethica-Part-V-JA-Reading.tex'
text=path.read_text()
for main,title,body,helper in [
    ('V15','同じ人に理解と喜びがあっても、喜びの向かう先は別',
     '共通モデルの同一人物について、変状の側面を捉える十全な観念と喜び51が成立する。だが、その喜びを神へ向けた普通の感情としては記録できない。理解と喜びの併存だけでは、理解からその喜びが生まれたことも示さない。',''),
    ('V16','愛が生じる機会と、精神を占める程度',
     '命題14・15を使い、比較相手の感情が生じた時点が愛の機会でもあることを導く。この段階では寄与の大きさを比べない。それぞれの時点での寄与と、合計を精神の占有に結びつける条件を、後の推論で別々に用いる。','V16OccasionCoverage'),
]:
    anchor=r'{\footnotesize\texttt{\detokenize{ThroughIIIEmbodied.'+main+r'}}}\par'
    if title not in text:
        assert text.count(anchor)==1, main
        extra='\n'+r'\Needspace{7\baselineskip}\textbf{'+title+r'}\par'+'\n'+body+r'\par'+'\n'
        if helper:
            extra+=r'{\footnotesize\texttt{\detokenize{CausalUnderstandingOfAffects.lean / '+helper+r'}}}\par'+'\n'
        text=text.replace(anchor,anchor+extra)
path.write_text(text)
path=here/'translation-source/V/Ethica-Part-V-JA-Reading.tex'
text=path.read_text()
for main,title,body,helper in [
    ('V17','神の属性が不変であることと、有限な観念の十全性',
     '第一部命題20の系2は、神の同じ属性がある場合に表現され、別の場合には表現されないという変化を排除する。この推論は、有限な人にとって真である観念をすべて十全とする推論とは別である。','V17NoDivineExpressionChange'),
    ('V18','十全な観念で説明されるのは、どの作用か',
     '第三部命題1と命題59を同じ作用に適用する。共通モデルでは、神の本質を捉える十全な観念は作用106を説明するが、同じ人に生じた悲しみ52を説明するわけではない。その悲しみまで消えるとはいえない。','V18SameAdequateOriginExcludesSadness'),
]:
    anchor=r'{\footnotesize\texttt{\detokenize{ThroughIIIEmbodied.'+main+r'}}}\par'
    if title not in text:
        assert text.count(anchor)==1, main
        extra='\n'+r'\Needspace{7\baselineskip}\textbf{'+title+r'}\par'+'\n'+body+r'\par'+'\n'
        extra+=r'{\footnotesize\texttt{\detokenize{CausalUnderstandingOfAffects.lean / '+helper+r'}}}\par'+'\n'
        text=text.replace(anchor,anchor+extra)
path.write_text(text)
path=here/'translation-source/V/Ethica-Part-V-JA-Reading.tex'
text=path.read_text()
for main,title,body,helper in [
    ('V19','愛が返らないことと、返礼を求めること',
     '命題17の系から、神が通常の感情として愛を返すことを除く。有限な人が返礼を何としても求めない、という結論をここから直接には出さない。合理的な目的として求めるなら実現可能でなければならない、という一歩を別に置く。','V19NoOrdinaryReturn'),
    ('V20','すでにある愛を支える原因だけを比べる',
     '第三部命題31で既存の愛と新たな支持を結びつける。そこで同じ作用に実際に加わった原因を特定してから、第五部命題8で強さを比較する。共通モデルでは神へ向く通常の喜びはないが、命題36の知的愛は成立する。前者の不在を後者の不在とは読まない。','V20StrengthFromNewJointCause'),
]:
    anchor=r'{\footnotesize\texttt{\detokenize{ThroughIIIEmbodied.'+main+r'}}}\par'
    if title not in text:
        assert text.count(anchor)==1, main
        extra='\n'+r'\Needspace{7\baselineskip}\textbf{'+title+r'}\par'+'\n'+body+r'\par'+'\n'
        extra+=r'{\footnotesize\texttt{\detokenize{CausalUnderstandingOfAffects.lean / '+helper+r'}}}\par'+'\n'
        text=text.replace(anchor,anchor+extra)
path.write_text(text)
path=here/'translation-source/V/Ethica-Part-V-JA-Reading.tex'
text=path.read_text()
for main,title,body,source,helper in [
    ('ThroughIIConstitution.V21','存続する身体と、その身体が思い出す対象',
     '想起には当人自身の身体に現時点の担い手が要る。共通モデルでは人物3の身体4が存続し、対象108を思い出すが、対象108はその時点には存在しない。想起が成立しても対象の現存は出ない。','CausalUnderstandingOfAffects.lean','V21RecallNeedsOwnCarrier'),
    ('ThroughVEternal.V22','本質の観念を得ることと、その必然的存在',
     '第一部命題25・公理4と第二部命題3を使う段階で、神の思惟から同じ身体4の本質を捉える観念を取り出す。第一部命題35で観念の必然的存在に進むには、その観念が神の力に含まれるという補完が別に要る。身体4の時間内の存続をこの観念の必然性とは同一視しない。','EternalMind.lean','V22ProjectedEssenceIdea'),
]:
    anchor=r'{\footnotesize\texttt{\detokenize{'+main+r'}}}\par'
    if title not in text:
        assert text.count(anchor)==1, main
        extra='\n'+r'\Needspace{7\baselineskip}\textbf{'+title+r'}\par'+'\n'+body+r'\par'+'\n'
        extra+=r'{\footnotesize\texttt{\detokenize{'+source+' / '+helper+r'}}}\par'+'\n'
        text=text.replace(anchor,anchor+extra)
path.write_text(text)
path=here/'translation-source/V/Ethica-Part-V-JA-Reading.tex'
text=path.read_text()
for main,title,body,source,helper in [
    ('ThroughVEternal.V23','自分の身体の本質と、精神の本質',
     '第二部命題13で当人の直接の対象である身体を特定し、第五部命題22で同じ身体の本質について必然的に存在する観念を得る。それを当の精神の本質に含める一歩には別の補完を使う。身体が失われた後の記憶の存続を意味しない。','EternalMind.lean','V23NecessaryIdeaOfDirectBody'),
    ('ThroughII.V24','個物の表す属性と、直観の出発点の属性',
     '第一部命題25の系で個物の表す属性を特定し、その属性の表現をよりよく捉えることと、神をよりよく理解することを分ける。共通モデルでは個物6が表すのは属性2であり、身体の本質についての出発点の観念が属する属性1とは一致しない。','CausalUnderstandingOfAffects.lean','V24ImprovedGraspOfExpression'),
]:
    anchor=r'{\footnotesize\texttt{\detokenize{'+main+r'}}}\par'
    if title not in text:
        assert text.count(anchor)==1, main
        extra='\n'+r'\Needspace{7\baselineskip}\textbf{'+title+r'}\par'+'\n'+body+r'\par'+'\n'
        extra+=r'{\footnotesize\texttt{\detokenize{'+source+' / '+helper+r'}}}\par'+'\n'
        text=text.replace(anchor,anchor+extra)
path.write_text(text)
path=here/'translation-source/V/Ethica-Part-V-JA-Reading.tex'
text=path.read_text()
for main,title,body,helper in [
    ('ThroughIVAgency.V25','努力の帰属と、努力の順位',
     '第四部命題22の系は、その徳ある作用が当人の努力に属することを与える。第二部命題41は、第三種の観念が十全で当人に利用できることを与える。ここまでは順位を使わない。第四部命題28による比較と、徳の順位を努力に移す条件は別である。','V25EffortAndAdequacyBeforeRanking'),
    ('ThroughII.V26','同じ目的について、前提を利用できる段階を比べる',
     '共通モデルでは、同じ人が同じ個物を理解するという目的を変えず、十全な前提を使える段階への移行を検査した。適性と欲望の大小はこの事例では同じ条件で表した。実際にその前提から第三種の認識を得ることと、欲望の強さを独立に測ることは別である。',''),
]:
    anchor=r'{\footnotesize\texttt{\detokenize{'+main+r'}}}\par'
    if title not in text:
        assert text.count(anchor)==1, main
        extra='\n'+r'\Needspace{7\baselineskip}\textbf{'+title+r'}\par'+'\n'+body+r'\par'+'\n'
        if helper:
            extra+=r'{\footnotesize\texttt{\detokenize{CausalUnderstandingOfAffects.lean / '+helper+r'}}}\par'+'\n'
        text=text.replace(anchor,anchor+extra)
path.write_text(text)
path=here/'translation-source/V/Ethica-Part-V-JA-Reading.tex'
text=path.read_text()
for main,title,body,helper in [
    ('V27','反省によって捉える観念と、最大の自己満足',
     '第二部命題43によって、当の直観の結論について別の十全な反省の観念を得る。それを自らの力の理解として捉える一歩に補完を使う。この段階は、喜びの最大性や自己満足の最大性を使わない。','V27OwnPowerBeforeMaximalSatisfaction'),
    ('V28','実際に使った第二種の前提',
     '共通モデルの実際の導出では、第二種の観念を前提として使い、第二部命題40から当の人に利用できる十全な第三種の結論を得る。第一種の認識だけではこの知識への欲望に至らないという排除とは、別の推論である。前の命題で反省するのは、この同じ結論の観念である。','V28FromActualRationalPremise'),
]:
    anchor=r'{\footnotesize\texttt{\detokenize{ThroughIIConstitution.'+main+r'}}}\par'
    if title not in text:
        assert text.count(anchor)==1, main
        extra='\n'+r'\Needspace{7\baselineskip}\textbf{'+title+r'}\par'+'\n'+body+r'\par'+'\n'
        extra+=r'{\footnotesize\texttt{\detokenize{CausalUnderstandingOfAffects.lean / '+helper+r'}}}\par'+'\n'
        text=text.replace(anchor,anchor+extra)
path.write_text(text)
path=here/'translation-source/V/Ethica-Part-V-JA-Reading.tex'
text=path.read_text()
for main,title,body,helper in [
    ('V29','認識の根拠の候補と、時間的な持続の排除',
     '命題23から当人の身体の永遠な側面を得る。そこから認識の根拠の候補を身体の持続と本質の二つに絞るには、ほかに根拠がないという補完が要る。持続を排除する補完も別に必要であり、後者で初めて本質が残る。','V29RoutesFromOwnEssentialBody'),
    ('V30','神への依存と、その依存を認識すること',
     '第一部命題15と第二部命題13により、精神とその直接の対象である身体が同じ神に依存することを得る。本人が自己と身体を認識し、その依存を理解する段階は別である。共通モデルでは自己の観念と当の身体の本質の観念を区別したうえで、後者を通して神を認識する。','V30DependenceOfMindAndItsBody'),
]:
    anchor=r'{\footnotesize\texttt{\detokenize{ThroughVEternalKnowledge.'+main+r'}}}\par'
    if title not in text:
        assert text.count(anchor)==1, main
        extra='\n'+r'\Needspace{7\baselineskip}\textbf{'+title+r'}\par'+'\n'+body+r'\par'+'\n'
        extra+=r'{\footnotesize\texttt{\detokenize{EternalKnowledge.lean / '+helper+r'}}}\par'+'\n'
        text=text.replace(anchor,anchor+extra)
path.write_text(text)
path=here/'translation-source/V/Ethica-Part-V-JA-Reading.tex'
text=path.read_text()
for main,title,body,helper in [
    ('V31','十全に理解することと、精神が原因として十分であること',
     '同じ一つの前提から実際に導出した結論について、第二部命題40で十全性と当人への利用可能性を得る。精神がその作用の説明に寄与することと、その精神だけで説明が尽くせることには、別々の補完を使う。','V31AdequacyFromSingletonDerivation'),
    ('V32','知的な充足と、時間内に記録された喜び',
     '共通モデルでは、実際の導出の結論が十全であり、その結論に対応する知的愛も成立する。しかし当の作用106には時間内の喜びの記録がなく、同じ人の別の作用51にはある。観念の十全性だけを根拠に、ある時点に喜びが生じたとはいえない。',''),
]:
    anchor=r'{\footnotesize\texttt{\detokenize{ThroughVEternalKnowledge.'+main+r'}}}\par'
    if title not in text:
        assert text.count(anchor)==1, main
        extra='\n'+r'\Needspace{7\baselineskip}\textbf{'+title+r'}\par'+'\n'+body+r'\par'+'\n'
        if helper:
            extra+=r'{\footnotesize\texttt{\detokenize{EternalKnowledge.lean / '+helper+r'}}}\par'+'\n'
        text=text.replace(anchor,anchor+extra)
path.write_text(text)
path=here/'translation-source/V/Ethica-Part-V-JA-Reading.tex'
text=path.read_text()
for main,title,body,helper in [
    (r'\detokenize{ThroughVEternalKnowledge.V33}','永遠の根拠から、知的愛の永遠の相へ',
     '実際の導出に永遠な根拠があることと、当の結論についての知的愛もその相を持つことは、別の補完を使う。原因から必然的に結果が出るというだけでは、結果が永遠の相を持つとはいえない。','V33EternalAspectFromActualRoute'),
    (r'\texttt{Ethica/Closed/IntellectualLoveAspects.lean / V34}','時間内の悲しみと、受動の因果的な分類',
     'この命題が排除するのは、当人の身体が存続しない時点に、当の身体に依存する受動が生じることだ。共通モデルでは時間内の悲しみ52と知的愛が併存するが、因果関係で定義した受動は別の作用5であり、52そのものではない。','V34NoDatedPassionWithoutThisBody'),
]:
    anchor=(r'{\footnotesize\texttt{'+main+r'}}\par' if main.startswith(r'\detokenize')
            else r'{\footnotesize'+main+r'}\par')
    if title not in text:
        assert text.count(anchor)==1, main
        extra='\n'+r'\Needspace{7\baselineskip}\textbf{'+title+r'}\par'+'\n'+body+r'\par'+'\n'
        extra+=r'{\footnotesize\texttt{\detokenize{IntellectualLoveAspects.lean / '+helper+r'}}}\par'+'\n'
        text=text.replace(anchor,anchor+extra)
path.write_text(text)
# Keep the V.34 explanatory block after both lines of the cited proof.
text=path.read_text()
start=r'\Needspace{7\baselineskip}\textbf{時間内の悲しみと、受動の因果的な分類}\par'
last=r'{\footnotesize\texttt{(EthicaPartV.V21 A.temporal h b e t direct).1}}\par'
i=text.index(start)
j=text.index(last)
if i < j:
    k=text.index(r'{\footnotesize\texttt{A.classifiesPassion h e t passion}}\par',i)
    block=text[i:k].strip()
    text=text[:i]+text[k:]
    text=text.replace(last,last+'\n'+block)
path.write_text(text)
path=here/'translation-source/V/Ethica-Part-V-JA-Reading.tex'
text=path.read_text()
for main,title,body,helper in [
    ('V35','包括的な観念から自己理解へ',
     '第二部命題3から神の包括的な観念を得る。その同じ観念で神が自己を理解し、自己を永遠な原因として捉えることに補完を用いる。こうして得た自己理解を無限な知的愛に結びつける条件は別である。','V35DivineSelfConceptionBeforeLove'),
    ('V36','同じ神への依存と、二つの観念の区別',
     '第一部命題15と命題14の系1で、有限な精神が依存する神を命題35の神に一致させる。そのうえで、有限な人の知的愛を神の働きの限定された表現とする。共通モデルでは神の包括的な観念に無限性を認めるが、有限な人の観念はそれとは別である。','V36SameGodForFiniteDependence'),
]:
    anchor=r'{\footnotesize\texttt{\detokenize{ThroughVEternalKnowledge.'+main+r'}}}\par'
    if title not in text:
        assert text.count(anchor)==1, main
        extra='\n'+r'\Needspace{7\baselineskip}\textbf{'+title+r'}\par'+'\n'+body+r'\par'+'\n'
        extra+=r'{\footnotesize\texttt{\detokenize{IntellectualLoveAspects.lean / '+helper+r'}}}\par'+'\n'
        text=text.replace(anchor,anchor+extra)
path.write_text(text)
path=here/'translation-source/V/Ethica-Part-V-JA-Reading.tex'
text=path.read_text()
for main,title,body,source,helper in [
    ('V37','永遠の相を失わないことと、想起の有無',
     '永遠の相で真である内容に反対するものは、その根拠を偽にするという条件を使う。この推論は、同じ人が対象を思い出すかどうかとは別である。共通モデルでは永遠の相は保たれ、対象108の想起は二つの時点のうち片方にだけ成立する。','IntellectualLoveAspects.lean','V37NoRemovalOfTrueAspect'),
    ('V38','理性による保存と、恐れの減少',
     '第二部命題44と第五部命題29を使う理性の経路は、命題37による直観の経路と異なる。どちらの経路からも、内容の集合が広がれば受動が弱まるとは直ちにいえない。さらに、弱まった受動を死への恐れの減少に結びつけるには別の補完を使う。','PreservedCognition.lean','V38ReasonedContentProtection'),
]:
    anchor=r'{\footnotesize\texttt{\detokenize{ThroughVEternalKnowledge.'+main+r'}}}\par'
    if title not in text:
        assert text.count(anchor)==1, main
        extra='\n'+r'\Needspace{7\baselineskip}\textbf{'+title+r'}\par'+'\n'+body+r'\par'+'\n'
        extra+=r'{\footnotesize\texttt{\detokenize{'+source+' / '+helper+r'}}}\par'+'\n'
        text=text.replace(anchor,anchor+extra)
path.write_text(text)
path=here/'translation-source/V/Ethica-Part-V-JA-Reading.tex'
text=path.read_text()
for anchor,title,body,source,helper in [
    (r'{\footnotesize\texttt{\detokenize{ThroughVEternalKnowledge.V39}}}\par','身体の働きの広さと、主たる愛の認識経路',
     '第四部命題38を使う段階では、補完を通じて身体の変状を整える力を得る。どの直観がその人の主たる愛に対応するかは、この段階では決まらない。共通モデルの身体4では、二つの働きが同じ観念で捉えられる。','BodilyPrincipalLove.lean','V39OrderingBeforePrincipalEpisode'),
    (r'{\footnotesize\texttt{PracticalIndependence.lean / ThroughIIIAgency.V40WithLocatedEffects}}\par','同じ人の作用の分類と、人どうしの比較',
     '共通モデルでは、同じ人の作用106は能動、作用5は受動であり、それぞれに逆の分類はつかない。この分類と、二人の完全性をそれぞれの作用の集合で比較することは別である。','PracticalIndependence.lean','V40LocatedOriginsDisjoint'),
]:
    if title not in text:
        assert text.count(anchor)==1, title
        extra='\n'+r'\Needspace{7\baselineskip}\textbf{'+title+r'}\par'+'\n'+body+r'\par'+'\n'
        extra+=r'{\footnotesize\texttt{\detokenize{'+source+' / '+helper+r'}}}\par'+'\n'
        text=text.replace(anchor,anchor+extra)
path.write_text(text)
path=here/'translation-source/V/Ethica-Part-V-JA-Reading.tex'
text=path.read_text()
for main,title,body,source,helper in [
    ('ThroughIVVirtue.V41FromRetainedGrounds','永遠性の知識を使わずに残る実践的な理由',
     '第四部命題22の系と命題24から、同じ行為が本人の努力に属し、本人に何の益があるかを得る。その根拠が両方の場面で使える場合に、どちらでも行為を優先する。永遠性を知らないというだけで根拠が得られるわけではない。','PracticalIndependence.lean','V41PriorityFromAvailableUtility'),
    ('ThroughVEternalKnowledge.V42','徳ある行為が実現することと、別の情念を抑えること',
     '第三部命題1と第四部命題23・24で、同じ知的愛を実現する行為が能動であり、理性に従うことを確かめる。共通モデルでは行為106と、その行為を選ぶ理由が同じでも、別の受動5に作用が及ぶ条件の有無で、実際に抑制できるかが変わる。','FreedomFromIntuition.lean','V42RealizedVirtuousAct'),
]:
    anchor=r'{\footnotesize\texttt{\detokenize{'+main+r'}}}\par'
    if title not in text:
        assert text.count(anchor)==1, main
        extra='\n'+r'\Needspace{7\baselineskip}\textbf{'+title+r'}\par'+'\n'+body+r'\par'+'\n'
        extra+=r'{\footnotesize\texttt{\detokenize{'+source+' / '+helper+r'}}}\par'+'\n'
        text=text.replace(anchor,anchor+extra)
path.write_text(text)

path=here/'translation-source/IV/Ethica-Part-IV-JA-Reading.tex'
text=path.read_text()
anchor=r'{\footnotesize\texttt{\detokenize{ScopedRationalEffort.lean / IV28ScopedCognitiveAndAct}}}\par'
label='ScopedRationalEffort.lean / IV28ScopedCognitiveActAndIntrinsicEffort'
if label not in text:
    assert text.count(anchor)==1
    extra=r'''
\Needspace{10\baselineskip}\textbf{善とせずに、同じ徳ある作用の努力まで導く}\par
本部命題26・27は、理性の努力の向かう先と、既に善であるものが理解を助けることを与える。逆に、十全な観念や神への依存から、ある項が実践的な善であるとはいえない。共通モデルでは、神そのものにも、その存在を表す観念の様態にも、本人にとっての善は成立しない。\par
対象が実体であるかという明示された比較では、神の観念が認識候補の上界となる。そこから生じる作用106について、命題23と命題22の系により当人の徳と努力まで確認できる。これは第五部命題25の努力を扱う部分に使えるが、努力や第三種の認識が全比較で最高だとはいわない。\par
{\footnotesize\texttt{\detokenize{ScopedRationalEffort.lean / IV28ScopedCognitiveActAndIntrinsicEffort}}}\par
'''
    text=text.replace(anchor,anchor+'\n'+extra)
path.write_text(text)
path=here/'translation-source/V/Ethica-Part-V-JA-Reading.tex'
text=path.read_text()
anchor=r'{\footnotesize\texttt{\detokenize{CausalUnderstandingOfAffects.lean / V25EffortAndAdequacyBeforeRanking}}}\par'
label='CausalUnderstandingOfAffects.lean / V25EffortFromActuallyDerivedThirdKind'
if label not in text:
    assert text.count(anchor)==1
    extra=r'''
\Needspace{10\baselineskip}\textbf{同じ行為に至っても、直観の前提は同じとは限らない}\par
実際に第三種の結論を導いたときは、第二部命題40、第三部命題1、第四部命題23と命題22の系を使い、その結論に由来する徳ある作用と努力を得る。この経路に実践的な善や最高位の仮定は要らない。共通モデルでは、神の存在を表す上位の観念と第三種の結論が同じ作用106に関わるが、第三種の結論を導く前提は前者ではない。\par
{\footnotesize\texttt{\detokenize{CausalUnderstandingOfAffects.lean / V25EffortFromActuallyDerivedThirdKind}}}\par
'''
    text=text.replace(anchor,anchor+'\n'+extra)
path.write_text(text)
path=here/'translation-source/II/Ethica-Part-II-JA-Proof-Trees-Working.tex'
text=path.read_text()
anchor=r'{\footnotesize\texttt{\detokenize{ThroughIIConstitution.II49}}}\par'
label='DivineKnowledgeAndVolition.lean / II49IdentityIfI04ProfilesAgree'
if label not in text:
    assert text.count(anchor)==1
    extra=r'''
\Needspace{10\baselineskip}\textbf{第二部定義2の一致と、第一部命題4の区別}\par
肯定とその観念を特定すれば、定義2によって存在と概念上の相互依存を得る。第一部命題4で同一性を導くには、属性と変状についての比較項目もすべて一致しなければならない。共通モデルの様態104と106は定義2の比較では一致するが、変状を比べる項目の一つでは区別される。この項目はあらかじめ「当の様態104であるか」を問うため、一致を仮定すると同一性をすでに要求する。原文が引用する定義2からは、その一致を導けない。\par
{\footnotesize\texttt{\detokenize{DivineKnowledgeAndVolition.lean / II49DependenceWithoutNumericalIdentity}}}\par
{\footnotesize\texttt{\detokenize{DivineKnowledgeAndVolition.lean / II49IdentityIfI04ProfilesAgree}}}\par
'''
    text=text.replace(anchor,anchor+'\n'+extra)
path.write_text(text)
path=here/'translation-source/II/Ethica-Part-II-JA-Proof-Trees-Working.tex'
text=path.read_text()
anchor=r'{\footnotesize\texttt{\detokenize{ThroughIIConstitution.II48}}}\par'
label='DivineKnowledgeAndVolition.lean / II48ForDeterminateWilling'
if label not in text:
    assert text.count(anchor)==1
    extra=r'''
\Needspace{9\baselineskip}\textbf{命題49と切り分けた、個別の意志作用の検証}\par
当の作用が主観念の現実の決定された作用であり、「独立」が別の決定因を持たないことを含むなら、命題13と命題9によってその独立性を否定できる。肯定と観念が同一かどうかは使わない。共通モデルでも、人3の一つの作用にこの経路が通る。主観念の対象である身体4と、作用を決定する別の原因は、同じ役割ではない。\par
{\footnotesize\texttt{\detokenize{DivineKnowledgeAndVolition.lean / II48ForDeterminateWilling}}}\par
'''
    text=text.replace(anchor,anchor+'\n'+extra)
path.write_text(text)
path=here/'translation-source/II/Ethica-Part-II-JA-Proof-Trees-Working.tex'
text=path.read_text()
anchor=r'\subsection*{命題10の系}'
label='II09cII10.lean / II10ForGodFromAbsenceCaseAgreement'
if label not in text:
    assert text.count(anchor)==1
    extra=r'''
\Needspace{9\baselineskip}\textbf{人間が不在になる事例で、当の実体は存在するか}\par
第一部命題11は、神が全体の許容事例で存在することを示す。それだけでは、第二部公理1の、人間が不在になる内在的事例に神が存在するとはいえない。実際にその二つを分ける反例では、第一部命題7と神の全体での必然的存在を認めても、当の内在的事例では人間と神がともに不在となり、定義2での相互依存を排除できない。\par
逆に、その不在事例へ同じ神の存在を移せるなら、定義2から人間も存在すると従い、矛盾が出る。共通モデルでは人間3が現実には存在し、内在的事例では不在になる。神0はその事例にも存在するため、この経路が通る。\par
{\footnotesize\texttt{\detokenize{II09cII10.lean / II10ForGodFromAbsenceCaseAgreement}}}\par
'''
    text=text.replace(anchor,extra+'\n'+anchor)
path.write_text(text)
path=here/'translation-source/I/Ethica-Part-I-Integrated-I01-I36.tex'
text=path.read_text()
anchor=r'\section*{命題8}'
label='I05I06Proof.lean / I07FromObtaining'
if label not in text:
    assert text.count(anchor)==1
    extra=r'''
\Needspace{8\baselineskip}\textbf{公理3を使えるのは、存在が現に成り立つ結果として与えられた場合}\par
ある事例で実体の存在を成り立つ結果として与えれば、公理3から、その事例で働く規定された原因が得られる。外からの存在原因は産出に当たるという補完と命題6の系で外因を排除し、定義1への接続から自己原因性を得る。この別経路は無条件に原因の存在を与えるB12を使わない。ただし、実体であることだけから、当の存在が結果として成り立つとはいえない。命題24では別に、他からの産出と自己原因が両立するかを問う。\par
{\footnotesize\texttt{\detokenize{I05I06Proof.lean / I07FromObtaining}}}\par
'''
    text=text.replace(anchor,extra+'\n'+anchor)
path.write_text(text)
path=here/'translation-source/I/Ethica-Part-I-Integrated-I01-I36.tex'
text=path.read_text()
anchor=r'\section*{命題24の系}'
label='I24Proof.lean / i24EquivalentToProducedClassification'
if label not in text:
    assert text.count(anchor)==1
    extra=r'''
\textbf{他からの産出と本質による存在を区別する}\par
命題6の系を認めると、「神が産出した別のものが自己原因なら、それは実体である」という範囲にB75を絞っても、命題24と同値になる。実体なら命題6の系によって他からの産出と矛盾する。逆に命題24を認めれば、前件の「神が産出した別のものが自己原因である」がすでに矛盾する。この分類を結論と独立した根拠にはできない。\par
反例では、公理・定義と命題6の系、命題7・11・14・15をすべて満たしながら、神が産出した様態1を自己原因とする。別の読みでは、同じ様態1が全許容事例に存在しても自己原因ではない。全事例での存在と、本質が存在を含むことは別である。\par
{\footnotesize\texttt{\detokenize{I24Proof.lean / i24EquivalentToProducedClassification}}}\par
'''
    # Add outside the series of source-translation minipages to keep the notes distinct.
    at=text.rfind(r'\par\noindent\begin{minipage}{\linewidth}',0,text.index(anchor))
    assert at!=-1
    text=text[:at]+r'\Needspace{9\baselineskip}'+'\n'+extra+'\n'+text[at:]
path.write_text(text)
path=here/'translation-source/I/Ethica-Part-I-Integrated-I01-I36.tex'
text=path.read_text()
anchor=r'\section*{命題25の系}'
label='I24cI25.lean / i25TwoBridgesAgreeAtSharedPair'
if label not in text:
    assert text.count(anchor)==1
    extra=r'''
\textbf{同じものを産出し保存することは、その本質の原因であることか}@P@
命題15・16とその系1、命題24の系をすべて満たす反例がある。神0が様態1を産出し、存在と持続の原因となり、様態1は神を通じて構想され、神の本性から従う。それでも本質の原因であるとはいえない。存在・持続・本質は、同じ対象についても別の因果命題である。@P@
当の様態が神を通じて構想され、その本性から従うことをすでに認めたとき、主証明に用いるB80と備考に用いるB81は、その一対に限ればどちらも本質原因の結論と同値になる。二つの証明経路は異なるが、その一歩について互いを独立に裏づけるわけではない。@P@
{\footnotesize\texttt{\detokenize{I24cI25.lean / i25TwoBridgesAgreeAtSharedPair}}}@P@
'''.replace('@P@',chr(92)+'par')
    at=text.rfind(r'\par\noindent\begin{minipage}{\linewidth}',0,text.index(anchor))
    assert at!=-1
    text=text[:at]+r'\Needspace{9\baselineskip}'+'\n'+extra+'\n'+text[at:]
path.write_text(text)
path=here/'translation-source/I/Ethica-Part-I-Integrated-I01-I36.tex'
text=path.read_text()
anchor=r'\section*{命題28}'
label='I26I27Audit.lean / i27EquivalentToSomeCauseAtAttempt'
if label not in text:
    assert text.count(anchor)==1
    extra=r'''
\textbf{指定された規定者と、その事例で働く原因は同じか}@P@
公理3によれば、解除が試みられた事例では、解除が成功しないことと、当の作用に規定された原因が少なくとも一つ働くことは同値である。その原因が神自身でなければならないとは従わない。命題26・27が成立するモデルでも、同じ作用について、一方の事例では神0が働き、もう一方では別の原因1が働く。神0は両事例で規定者だが、後者の事例では自身は働かない。B85はこの違いを許さない条件であり、命題27の結論より強い。@P@
両事例で解除が試みられた場合に限り、命題26で同じ神の規定を得て、命題27で他方でも作用が成り立つと示せる。これは命題29の作用の部分に限った経路で、事物の存在不変性や、解除を試みない事例までは扱わない。@P@
{\footnotesize\texttt{\detokenize{I26I27Audit.lean / i27EquivalentToSomeCauseAtAttempt}}}@P@
{\footnotesize\texttt{\detokenize{I26I27Audit.lean / i29OperationInvariantWhenBothCasesAttempt}}}@P@
'''.replace('@P@',chr(92)+'par')
    at=text.rfind(r'\par\noindent\begin{minipage}{\linewidth}',0,text.index(anchor))
    assert at!=-1
    text=text[:at]+r'\Needspace{11\baselineskip}'+'\n'+extra+'\n'+text[at:]
path.write_text(text)
path=here/'translation-source/I/Ethica-Part-I-Integrated-I01-I36.tex'
text=path.read_text()
anchor=r'\section*{命題29の備考}'
label='OperativeOrderModelAudit.lean / i29OperationIffCauseTransport'
if label not in text:
    assert text.count(anchor)==1
    extra=r'''
\hypertarget{I29TargetTransport}{}\textbf{同じ秩序でも、同じ作用が成り立つとは限らない}@P@
命題26・27を満たすモデルで、個物1は、同じ秩序とされた二つの事例に存在する。一方では作用の解除が試みられて失敗し、作用が成り立つ。他方では解除を試みず、作用は成り立たない。命題27に反しないが、作用の不変性を含む命題29・33はどちらも成り立たない。@P@
公理3から正確に言えるのは、当の作用を支える原因が一方にあるなら他方にもある、という条件が双方向に成り立つことと、作用が両事例で同じく成立または不成立であることが同値だ、ということである。原因の同一性までは要らない。命題29・33を満たしながら、作用を支える原因だけが異なるモデルも確認した。この検査は作用の成立の比較であり、原文の「別の仕方」全体を尽くすものではない。@P@
{\footnotesize\texttt{\detokenize{OperativeOrderModelAudit.lean / i29OperationIffCauseTransport}}}@P@
'''.replace('@P@',chr(92)+'par')
    at=text.rfind(r'\par\noindent\begin{minipage}{\linewidth}',0,text.index(anchor))
    assert at!=-1
    text=text[:at]+r'\Needspace{10\baselineskip}'+'\n'+extra+'\n'+text[at:]
    anchor33=r'\section*{命題33}'
    assert text.count(anchor33)==1
    text=text.replace(anchor33,anchor33+'\n'+r'\noindent 作用の不変性と原因の同一性の区別は、\hyperlink{I29TargetTransport}{命題29の事例間比較}を参照。\par')
path.write_text(text)
path=here/'translation-source/I/Ethica-Part-I-Integrated-I01-I36.tex'
text=path.read_text()
anchor=r'\section*{命題33の備考1}'
label='I32I33Audit.lean / i33B100AtPairIffSameOrder'
if label not in text:
    assert text.count(anchor)==1
    extra=r'''
\textbf{神が一つであることと、秩序が一つであること}@P@
命題11と補完で、候補となる神はすべて現実に存在するとする。命題14の系1によれば、そのような神は同一である。すると、当の二事例について「異なる秩序なら別の神がいる」というB100の一歩は、二事例が同じ秩序であることと同値になる。前者からは別の神がいないため秩序の一致が従い、後者からは「異なる秩序なら」の前件が成立しない。この一歩は秩序の一致の独立した根拠にはならない。@P@
神が一つで、命題16・29が成立し、存在・作用・働く原因がすべて一致しても、秩序を表す関係だけは異なりうる。これは形式化で秩序を独立した関係にした場合の反例であって、原文における別の秩序の実在を肯定するものではない。@P@
{\footnotesize\texttt{\detokenize{I32I33Audit.lean / i33B100AtPairIffSameOrder}}}@P@
{\footnotesize\texttt{\detokenize{I32I33Audit.lean / i33UnderI29IffAllOrdersSame}}}@P@
'''.replace('@P@',chr(92)+'par')
    at=text.rfind(r'\par\noindent\begin{minipage}{\linewidth}',0,text.index(anchor))
    assert at!=-1
    text=text[:at]+r'\Needspace{11\baselineskip}'+'\n'+extra+'\n'+text[at:]
path.write_text(text)
path=here/'translation-source/I/Ethica-Part-I-Integrated-I01-I36.tex'
text=path.read_text()
anchor=r'\section*{命題19}'
label='I17I18Audit.lean / i18CanHoldWithoutB57Coverage'
if label not in text:
    assert text.count(anchor)==1
    extra=r'''
\textbf{内在するものが、知性の範囲に入るとは限らない}@P@
命題18と命題16の系1をともに満たしても、神に内在し、その存在に神が原因として関わる様態を、知性の範囲から外せるモデルがある。命題18の結論と、現実の非神的な様態をすべて知性の範囲に入れる補完B57とは別の主張である。この違いが、第二部命題3で観念そのものを得ることと、命題4でその内容の範囲を定めることの区別にもつながる。@P@
{\footnotesize\texttt{\detokenize{I17I18Audit.lean / i18CanHoldWithoutB57Coverage}}}@P@
'''.replace('@P@',chr(92)+'par')
    at=text.rfind(r'\par\noindent\begin{minipage}{\linewidth}',0,text.index(anchor))
    assert at!=-1
    text=text[:at]+r'\Needspace{8\baselineskip}'+'\n'+extra+'\n'+text[at:]
path.write_text(text)
path=here/'translation-source/II/Ethica-Part-II-JA-Proof-Trees-Working.tex'
text=path.read_text()
anchor=r'{\footnotesize\texttt{\detokenize{FormalIdeas.lean / ThroughII.II04FixedContent}}}\par'
label='ScopeOfComprehensiveIdea.lean / II04ActualContentIffIntellectScope'
if label not in text:
    assert text.count(anchor)==1
    extra=r'''
\Needspace{9\baselineskip}\textbf{包括観念があることと、当の様態を含むこと}@P@
第一部命題18と知性の範囲の補完B57を保ち、第二部の定義・公理を満たしながら、包括観念の候補だけを持たない解釈が作れる。その候補は命題3の証明で別に必要になる。候補と命題4の内容規約が与えられた後は、神とは別のものがその観念に含まれることと、第一部の知性の範囲に入ることが同値になる。内容の規約と第一部命題16を使うのであって、候補一つの存在だけから全対象を得るわけではない。@P@
{\footnotesize\texttt{\detokenize{ScopeOfComprehensiveIdea.lean / II04ActualContentIffIntellectScope}}}@P@
'''.replace('@P@',chr(92)+'par')
    text=text.replace(anchor,anchor+'\n'+extra)
path.write_text(text)
path=here/'translation-source/II/Ethica-Part-II-JA-Proof-Trees-Working.tex'
text=path.read_text()
anchor=r'{\footnotesize\texttt{\detokenize{ScopeOfComprehensiveIdea.lean / II04ActualContentIffIntellectScope}}}\par'
label='ScopeOfComprehensiveIdea.lean / II04SameTokenViaFormalMode'
if label not in text:
    assert text.count(anchor)==1
    extra=r'''
\Needspace{10\baselineskip}\textbf{内容を一つに定めても、観念は一つとは限らない}@P@
共通モデルで、観念の対象とそれぞれの形式的様態を変えず、既存の観念を一つだけ包括候補に加えた。すると、候補を得る条件、現実の知性に属する条件、内容の範囲を定める条件をすべて満たしながら、二つの候補は同じ内容をもち、しかも別の形式的様態として存在する。本来の候補に加えて何を包括候補と認めるかという条件だけを変えた比較である。@P@
二つの観念が同一だと示すには、まず内容の一致から様態の一致を得て、次に同じ様態に別の観念を割り当てないと示せばよい。このモデルは後者を満たしているが、前者を満たさない。したがって、様態が観念を区別できることだけでは、命題4の観念の一意性を導けない。@P@
{\footnotesize\texttt{\detokenize{ScopeOfComprehensiveIdea.lean / II04SameTokenViaFormalMode}}}@P@
'''.replace('@P@',chr(92)+'par')
    text=text.replace(anchor,anchor+'\n'+extra)
path.write_text(text)
path=here/'translation-source/II/Ethica-Part-II-JA-Proof-Trees-Working.tex'
text=path.read_text()
anchor=r'\subsection*{命題5の包括観念の例}'
label='CandidateNeutralFormalIdeas.lean / II05ForActualIdea'
if label not in text:
    assert text.count(anchor)==1
    extra=r'''
\Needspace{9\baselineskip}\textbf{二つの包括候補に、同じ思惟の説明が成り立つ}@P@
命題4の一意性を用いず、現実に存在する観念の様態が思惟に属することから、この説明経路を組み直した。候補が二つある共通モデルで、別々の形式的様態を、どちらも同じ思惟属性で説明できる。候補を一つに限る理由も、様態を同一とする理由も、この説明には要らない。@P@
神そのものを表す候補では、神は当の様態の実際の存在原因である。排除されるのは、その神を「表象された対象である」という資格で説明に使うことだけである。この区別には、形式因を属性のもとで説明する規約を使う。@P@
{\footnotesize\texttt{\detokenize{CandidateNeutralFormalIdeas.lean / II05ForActualIdea}}}@P@
'''.replace('@P@',chr(92)+'par')
    text=text.replace(anchor,extra+'\n'+anchor)
path.write_text(text)
path=here/'translation-source/II/Ethica-Part-II-JA-Proof-Trees-Working.tex'
text=path.read_text()
anchor=r'{\footnotesize\texttt{\detokenize{ThroughII.II07Actual / II07ActualPaths}}}\par'
label='CoherentIdeaPaths.lean / II07LiftAlongTagSection'
if label not in text:
    assert text.count(anchor)==1
    extra=r'''
\Needspace{9\baselineskip}\textbf{一つの中間観念を共有する列}@P@
現実の事物ごとに、その存在を表す観念を一つ選んで固定する。隣り合う二つの因果関係に命題7を適用すると、どちらも同じ中間観念を使うため、観念の列としてつなげられる。逆に、観念列から事物の列へ戻すときは、両端だけでなく途中の各観念にも、現実の事物の存在を表すという条件が要る。@P@
共通モデルでは身体 $108\to4\to8$ に沿う観念列を確認した。ただし最初の二つの観念では、108の観念の形式的様態は、4の観念の形式的様態の存在原因ではない。命題7の観念間の連結は、命題9の形式的先行項の列と同じではない。@P@
{\footnotesize\texttt{\detokenize{CoherentIdeaPaths.lean / II07LiftAlongTagSection}}}@P@
{\footnotesize\texttt{\detokenize{CoherentIdeaPaths.lean / II07ProjectTypedIdeaPath}}}@P@
'''.replace('@P@',chr(92)+'par')
    text=text.replace(anchor,anchor+'\n'+extra)
path.write_text(text)
path=here/'translation-source/II/Ethica-Part-II-JA-Proof-Trees-Working.tex'
text=path.read_text()
anchor=r'{\footnotesize\texttt{FormalIdeas.lean / ThroughII.II09WithFormalRole}}\par'
label='CoherentIdeaPaths.lean / II09ProjectAlignedFormalPath'
if label not in text:
    assert text.count(anchor)==1
    extra=r'''
\Needspace{9\baselineskip}\textbf{形式的な先行項から、その表象対象の原因は従うか}@P@
共通モデルでは、個物6の存在を表す観念の形式的様態227が、身体4を表す観念の形式的様態223の存在と作用を規定する。にもかかわらず、個物6は身体4の存在原因ではなく、命題7の観念間の連結もない。命題7の列から命題9の列へ移せないだけでなく、逆向きも成り立たない。@P@
他方、身体4と8では、観念の形式的先行関係と命題7の連結の両方を確認できる。各段階でこの二つを確かめ、各観念が現実の事物の存在を表すなら、表示された列を事物の因果列に戻せる。形式的先行関係だけを使うのではない。@P@
{\footnotesize\texttt{\detokenize{CoherentIdeaPaths.lean / II09ProjectAlignedFormalPath}}}@P@
'''.replace('@P@',chr(92)+'par')
    text=text.replace(anchor,anchor+'\n'+extra)
path.write_text(text)
path=here/'translation-source/II/Ethica-Part-II-JA-Proof-Trees-Working.tex'
text=path.read_text()
anchor=r'\subsection*{命題11の系}'
label='ConstitutiveNecessity.lean / II13PrimaryBodyNecessaryYetNotStable'
if label not in text:
    assert text.count(anchor)==1
    extra=r'''
\Needspace{12\baselineskip}\textbf{全事例に存在する有限な身体}@P@
命題13が人間3の一次観念の対象として同定する身体4は、第一部命題33のもとでは全体の許容事例すべてに存在する。しかも身体4は類内で有限なので、命題21・22が扱う安定した無限の効果ではない。第二部公理1により、人間3が存在しない内在事例も残る。全体の事例での身体の必然的存在を、その内在事例における人間の存在へは移せない。@P@
一次観念の対象が現実に存在し、類内で有限だと既に分かっている場合、命題11の属性経路を与える補完だけで、その対象の存在が規定されていると分かる。規定されていなければ、同補完が命題21・22の無限の経路を要求し、類内有限性と矛盾するからである。この限定経路は、人間の内在事例に存在を移す補完を使わない。@P@
{\footnotesize\texttt{\detokenize{ConstitutiveNecessity.lean / II11DeterminationIfFiniteKind}}}@P@
{\footnotesize\texttt{\detokenize{ConstitutiveNecessity.lean / II13PrimaryBodyNecessaryYetNotStable}}}@P@
'''.replace('@P@',chr(92)+'par')
    text=text.replace(anchor,extra+'\n'+anchor)
path.write_text(text)
path=here/'translation-source/II/Ethica-Part-II-JA-Proof-Trees-Working.tex'
text=path.read_text()
anchor=r'{\footnotesize\texttt{\detokenize{ConstitutiveNecessity.lean / II13PrimaryBodyNecessaryYetNotStable}}}\par'
label='CompositeRecallInventory.lean / compositeII11AttributeRouteNeedsMoreThanCore'
if label not in text:
    assert text.count(anchor)==1
    extra=r'''
\Needspace{8\baselineskip}\textbf{属性経路の補完は、既出命題から出るか}@P@
同じ対象領域で身体4の「存在が規定されている」という印だけを外した。第一・第二部の原文層、第一部命題21・22・33、身体4の現実存在・類内有限性・一次観念との関係はすべて保たれる。それでも属性経路の補完は成立しない。一次観念の対象にその経路があれば、命題21・22から身体4は安定した無限の効果となり、類内有限性に反する。この反例は属性経路を与える補完の不足根拠であって、命題11の全結論を否定するものではない。@P@
{\footnotesize\texttt{\detokenize{CompositeRecallInventory.lean / compositeII11AttributeRouteNeedsMoreThanCore}}}@P@
'''.replace('@P@',chr(92)+'par')
    text=text.replace(anchor,anchor+'\n'+extra)
path.write_text(text)
path=here/'translation-source/II/Ethica-Part-II-JA-Proof-Trees-Working.tex'
text=path.read_text()
anchor=r'{\footnotesize\texttt{\detokenize{ThroughIIConstitution.II12}}}\par'
label='CompositeRecallInventory.lean / compositeII12SameObjectCausalityDoesNotGivePerception'
if label not in text:
    assert text.count(anchor)==1
    extra=r'''
\Needspace{9\baselineskip}\textbf{同じ対象を表す観念が、同じ精神に帰属するとは限らない}@P@
身体4の作用を表す観念について、その人間3の精神への帰属と知覚だけを外した。原文層、命題11の一次観念、命題9の系の同じ対象をもつ形式的な先行観念は保たれる。「その精神として神にある」と「その精神が知覚する」の同値も保たれるが、この作用を表せる観念は一つしかなく、その精神はそれを知覚しない。この場合、命題11の系を使う前に、命題9の系の観念を当の精神に帰属させる補完が必要である。@P@
{\footnotesize\texttt{\detokenize{CompositeRecallInventory.lean / compositeII12SameObjectCausalityDoesNotGivePerception}}}@P@
'''.replace('@P@',chr(92)+'par')
    text=text.replace(anchor,anchor+'\n'+extra)
path.write_text(text)
path=here/'translation-source/II/Ethica-Part-II-JA-Proof-Trees-Working.tex'
text=path.read_text()
anchor=r'{\footnotesize\texttt{\detokenize{ThroughIIConstitution.II13}}}\par'
label='DirectObjectUniqueness.lean / II13DirectUniquenessFromUniquePrimary'
if label not in text:
    assert text.count(anchor)==1
    extra=r'''
\Needspace{11\baselineskip}\textbf{一次観念を固定した場合の一意性}@P@
一次観念が同じ一つ $j$ だと別に分かり、直接の対象 $x$ ごとにその存在を表す一次観念があるなら、その観念も $j$ である。$j$ が身体 $b$ の存在を表していれば $x=b$。この別経路では、別対象の結果を第二部公理5で排除する必要がない。@P@
他方、直接の対象として身体8を追加しても、身体4の一次観念と命題12の知覚は保たれる。身体8にも第一部命題36による結果があるが、身体8の存在を表す一次観念はない。したがって直接の対象を一次観念へ戻す補完は別に要る。一次観念自体の一意性が原文の根拠だけで従うとはしていない。@P@
{\footnotesize\texttt{\detokenize{DirectObjectUniqueness.lean / II13DirectUniquenessFromUniquePrimary}}}@P@
{\footnotesize\texttt{\detokenize{CompositeRecallInventory.lean / compositeII13ExtraDirectBodyNeedsPrimaryLink}}}@P@
'''.replace('@P@',chr(92)+'par')
    text=text.replace(anchor,anchor+'\n'+extra)
path.write_text(text)
path=here/'translation-source/II/Ethica-Part-II-JA-Proof-Trees-Working.tex'
text=path.read_text()
anchor=r'\subsubsection*{命題13の備考（訳）}'
label='SensedConstitution.lean / II13cSensedConstitutivePair'
if label not in text:
    assert text.count(anchor)==1
    extra=r'''
\Needspace{9\baselineskip}\textbf{感じられる身体と、心身の構成を区別する}@P@
命題13で同定した身体は、当の人が感じる現実の身体であり、同じ身体の存在を表す一次観念がある。この二つの証人は、独立の「心身を構成する」という関係に頼らず取り出せる。@P@
共通モデルからその構成関係だけを外しても、本文の命題13と、上の身体・感覚・一次観念は保たれる。したがって、それらから構成関係へ進むには明示した補完が要る。また、ここでいう「感じる」は身体についての感覚があることを指し、感覚に現れる個々の特徴がすべて実在するという結論ではない。@P@
{\footnotesize\texttt{\detokenize{SensedConstitution.lean / II13cSensedConstitutivePair}}}@P@
{\footnotesize\texttt{\detokenize{CompositeRecallInventory.lean / compositeII13cSensedPairDoesNotGiveIndependentComposition}}}@P@
'''.replace('@P@',chr(92)+'par')
    text=text.replace(anchor,extra+'\n'+anchor)
path.write_text(text)
path=here/'translation-source/II/Ethica-Part-II-JA-Proof-Trees-Working.tex'
text=path.read_text()
anchor=r'{\footnotesize\texttt{\detokenize{ThroughIIConstitution.II15}}}\par'
label='OrderedBodyParts.lean / II15OrderedPartsBeforeMereology'
if label not in text:
    assert text.count(anchor)==1
    extra=r'''
\Needspace{10\baselineskip}\textbf{観念の因果順序と、精神を構成する真部分}@P@
身体の異なる部分には、それぞれの存在を表す別々の観念がある。命題7を使って各観念から身体全体の観念への連結を得る。さらに命題8の系から、各部分の本質の観念が包括観念に含まれ、その部分の持続中の存在を表すことを得る。ここまでは「観念の真部分」を使わない。@P@
真部分であることだけを観念112に限っても、複数の観念とその連結は保たれる。観念108には元の推論が求める連結・包含・表象の条件が揃っているが、もはや真部分ではない。したがって、観念が二つあることから、精神を構成する真部分が二つあるとはいえない。@P@
{\footnotesize\texttt{\detokenize{OrderedBodyParts.lean / II15OrderedPartsBeforeMereology}}}@P@
{\footnotesize\texttt{\detokenize{CompositeRecallInventory.lean / compositeII15OrderedFamilyWithOnlyOneProperPart}}}@P@
'''.replace('@P@',chr(92)+'par')
    text=text.replace(anchor,anchor+'\n'+extra)
path.write_text(text)
path=here/'translation-source/II/Ethica-Part-II-JA-Proof-Trees-Working.tex'
text=path.read_text()
anchor=r'{\footnotesize\texttt{\detokenize{ThroughIIConstitution.II16c1}}}\par'
label='ActualContributorFamily.lean / II16c1AlongActualContributorFamily'
if label not in text:
    assert text.count(anchor)==1
    extra=r'''
\Needspace{9\baselineskip}\textbf{外部物体の数と知覚の数を分ける}@P@
身体4では、外部物体108と120が別々の作用に関わることを直接確かめた。その二つに命題16と知覚の経路を適用すると、それぞれ外部物体と自己身体の両方の本性が知覚に含まれる。身体のあらゆる部分で外部物体を選べるという一般則は不要である。@P@
実際、身体部分108は二つの外部作用を受けうるが、同じ意味での共同の作用はその部分にはない。逆に主たる身体4では、外部物体と作用がそれぞれ異なっても、両作用の観念は同じ8である。外部物体が二つあることは、知覚が二つあることを意味しない。@P@
{\footnotesize\texttt{\detokenize{ActualContributorFamily.lean / II16c1AlongActualContributorFamily}}}@P@
'''.replace('@P@',chr(92)+'par')
    text=text.replace(anchor,anchor+'\n'+extra)
path.write_text(text)
path=here/'translation-source/II/Ethica-Part-II-JA-Proof-Trees-Working.tex'
text=path.read_text()
anchor=r'\subsection*{命題16の系2：局所反例}'
label='ObservedEpisodeScope.lean / II16ObservedEpisodeWithBothNatures'
if label not in text:
    assert text.count(anchor)==1
    extra=r'''
\Needspace{12\baselineskip}\textbf{同じ知覚に対応する共同作用をすべて比べる}@P@
比較を数値化せず、観念8を知覚する共同作用について、自己身体 $b$ と外部物体 $e$ にどんな組がありうるかを調べる。$J_8(b,e)$ は、そのような作用があることを表す。この比較では最初から $b=4$ を仮定せず、モデル上の共同作用と命題16の知覚の経路を突き合わせる。
\begin{equation*}
J_8(b,e)\quad\longleftrightarrow\quad b=4\ \land\ (e=108\lor e=120).
\end{equation*}
自己身体には一つの候補しかないが、外部物体には二つ残る。共同作用をこの範囲に限った結果であり、どの知覚も自己身体の本性を外部物体よりよく示すとはいえない。また、身体4に定まることは、その身体を直接に知ることではない。命題19の直接知の否定と両立する。@P@
{\footnotesize\texttt{\detokenize{ObservedEpisodeScope.lean / II16ObservedEpisodeWithBothNatures}}}@P@
{\footnotesize\texttt{\detokenize{CompositeRecallInventory.lean / compositeII16c2ExactJointEpisodeFiberForIdea8}}}@P@
'''.replace('@P@',chr(92)+'par')
    # Preserve the original translation before presenting the alternate reading.
    at=text.index(r'\Needspace{8\baselineskip}',text.index(anchor))
    text=text[:at]+extra+'\n'+text[at:]
path.write_text(text)
path=here/'translation-source/II/Ethica-Part-II-JA-Proof-Trees-Working.tex'
text=path.read_text()
anchor=r'{\footnotesize\texttt{\detokenize{ThroughIIConstitution.II17}}}\par'
label='CompositeRecallInventory.lean / compositeII17SameBlockMarkDifferentCessation'
if label not in text:
    assert text.count(anchor)==1
    extra=r'''
\Needspace{10\baselineskip}\textbf{「まで」はその後の停止まで含むか}@P@
物体120を現前するものとして思い浮かべる同じ人について、時点1に現前を排除する標識を置く。二つの比較モデルで、その標識、残った痕跡、身体の変状、物体120の不在を同じにした。どちらも現行の三つの想像の補完を満たし、標識のない時点0では呈示がある。それでも時点1では、片方で呈示が続き、もう片方で止まる。@P@
したがって「排除がなければ現前として呈示する」という向きだけから、排除があるときに止まるとはいえない。停止まで形式化するには、排除の標識が当の呈示を抑えることを別に示す必要がある。@P@
{\footnotesize\texttt{\detokenize{CompositeRecallInventory.lean / compositeII17SameBlockMarkDifferentCessation}}}@P@
'''.replace('@P@',chr(92)+'par')
    text=text.replace(anchor,anchor+'\n'+extra)
path.write_text(text)
path=here/'translation-source/II/Ethica-Part-II-JA-Proof-Trees-Working.tex'
text=path.read_text()
anchor=r'{\footnotesize\texttt{\detokenize{ThroughIIConstitution.II18}}}\par'
label='CompositeRecallInventory.lean / compositeII18SameLaterPerceptDoesNotReverseRecall'
if label not in text:
    assert text.count(anchor)==1
    extra=r'''
\Needspace{10\baselineskip}\textbf{同時に経験したことと、逆向きにも想起すること}@P@
物体120と108を同時に経験した同じ人について、後の同じ時点を比べる。どちらの物体も同じ観念8によって呈示される。しかし120には痕跡の再生があり、命題18の経路で108を思い出す。逆に108が呈示されても、108の痕跡が再生されたわけではなく、120の想起はない。@P@
同時に経験した関係の向きを入れ替えても、その後の呈示がどの痕跡から生じたかまでは入れ替わらない。同じ観念を持つことと、同じ経路でそれを想起したことを区別する。@P@
{\footnotesize\texttt{\detokenize{CompositeRecallInventory.lean / compositeII18SameLaterPerceptDoesNotReverseRecall}}}@P@
'''.replace('@P@',chr(92)+'par')
    text=text.replace(anchor,anchor+'\n'+extra)
path.write_text(text)
path=here/'translation-source/II/Ethica-Part-II-JA-Proof-Trees-Working.tex'
text=path.read_text()
anchor=r'{\footnotesize\texttt{\detokenize{ThroughIIConstitution.II19}}}\par'
label='CompositeRecallInventory.lean / compositeII19ExactRenewalExclusionFailsForLinked108'
if label not in text:
    assert text.count(anchor)==1
    extra=r'''
\Needspace{10\baselineskip}\textbf{他の物体に依存しても、当の精神への帰属は排除されない}@P@
身体4は外物108と112に依存して更新される。それぞれの存在を表す観念から、身体4の一次観念への連結も命題7によって得られる。身体と因果関係を変えず、その一次観念を当の精神が知覚するとした比較モデルは、原文層と命題11の系の帰属と知覚の同値を保つ。@P@
この比較モデルでは、更新のために他の物体に依存することと、当の精神に一次観念が帰属することが両立する。元のモデルで変状を通じる認識に限るには、更新の連結が一次観念の帰属を排除するという補完が要る。@P@
{\footnotesize\texttt{\detokenize{CompositeRecallInventory.lean / compositeII19ExactRenewalExclusionFailsForLinked108}}}@P@
'''.replace('@P@',chr(92)+'par')
    text=text.replace(anchor,anchor+'\n'+extra)
path.write_text(text)
path=here/'translation-source/II/Ethica-Part-II-JA-Proof-Trees-Working.tex'
text=path.read_text()
anchor=r'{\footnotesize\texttt{\detokenize{ThroughIIConstitution.II20}}}\par'
label='CompositeRecallInventory.lean / compositeII20SameAttributeButDistinctFiniteCauses'
if label not in text:
    assert text.count(anchor)==1
    extra=r'''
\Needspace{10\baselineskip}\textbf{反省の対象と、反省観念を生む有限な原因}@P@
共通モデルで一次観念4の形式的様態は223、反省観念223の形式的様態は1095である。反省観念は223の存在を表すが、その形式的様態1095を生む有限な観念の様態は1099だけである。一次観念の形式的様態223はその直接の原因ではない。@P@
一次観念の様態223には別の有限な原因227があり、両方の直接原因となる観念の様態はない。それでも、命題20の経路では一次観念と反省観念を神の同じ思惟属性のもとで説明できる。「同じ仕方」を、有限な直接原因が同じだという意味にはしない。@P@
{\footnotesize\texttt{\detokenize{CompositeRecallInventory.lean / compositeII20SameAttributeButDistinctFiniteCauses}}}@P@
'''.replace('@P@',chr(92)+'par')
    text=text.replace(anchor,anchor+'\n'+extra)
path.write_text(text)
path=here/'translation-source/II/Ethica-Part-II-JA-Proof-Trees-Working.tex'
text=path.read_text()
anchor=r'{\footnotesize\texttt{\detokenize{ThroughIIConstitution.II21}}}\par'
label='UnionScope.lean / II21TagAndActualSufficeForReflectionUnion'
if label not in text:
    assert text.count(anchor)==1
    extra=r'''
\Needspace{10\baselineskip}\textbf{「同じ結合」をどう定めるか}@P@
結合を「観念が現に存在し、その対象の存在を表すこと」と定めるなら、反省観念は命題20によってこの条件を満たす。身体と一次観念の結合から移す補完は、この定義のもとではいらない。@P@
比較のため、結合を身体を対象とする場合に限った。すると身体4と一次観念の結合は保たれ、同じ反省観念も現に存在するが、その対象は身体ではなく思惟の様態223なので、第二の結合は成り立たない。反省の対象と実在だけでは、より強い意味で同じ結合を移すことはできない。@P@
{\footnotesize\texttt{\detokenize{UnionScope.lean / II21TagAndActualSufficeForReflectionUnion}}}@P@
{\footnotesize\texttt{\detokenize{CompositeRecallInventory.lean / compositeII21BodilyFirstUnionNeedNotExtendToReflection}}}@P@
'''.replace('@P@',chr(92)+'par')
    text=text.replace(anchor,anchor+'\n'+extra)
path.write_text(text)
path=here/'translation-source/II/Ethica-Part-II-JA-Proof-Trees-Working.tex'
text=path.read_text()
anchor=r'{\footnotesize\texttt{\detokenize{ThroughIIConstitution.II22}}}\par'
label='CompositeRecallInventory.lean / compositeII22SameSubjectScopeNeedsBridge'
if label not in text:
    assert text.count(anchor)==1
    extra=r'''
\Needspace{9\baselineskip}\textbf{反省観念が在ることと、当の精神がそれを知覚すること}@P@
身体の変状を観念8によって知覚する人について、その観念を対象とする反省観念219は現に存在し、神のうちにある。そこで219の当の精神への帰属と知覚だけを外して比較した。命題21で用いた二つの結合は保たれ、観念8もその人に知覚される。@P@
それでも219はその人には知覚されない。反省観念の存在を得た後、誰の精神の知覚なのかを定める補完が要る。ここでの219は変状観念8の反省であり、身体の一次観念の反省である223とは別である。@P@
{\footnotesize\texttt{\detokenize{CompositeRecallInventory.lean / compositeII22SameSubjectScopeNeedsBridge}}}@P@
'''.replace('@P@',chr(92)+'par')
    text=text.replace(anchor,anchor+'\n'+extra)
path.write_text(text)
path=here/'translation-source/II/Ethica-Part-II-JA-Proof-Trees-Working.tex'
text=path.read_text()
anchor=r'{\footnotesize\texttt{\detokenize{ThroughIIConstitution.II23}}}\par'
label='SelfAwarenessScope.lean / II23OwnReflectedAffectionWitness'
if label not in text:
    assert text.count(anchor)==1
    extra=r'''
\Needspace{9\baselineskip}\textbf{変状についての反省は、元の作用を区別できるか}@P@
身体4の二つの作用それぞれについて、その変状の知覚と反省観念の知覚を命題22から取り、命題16を使って当の身体に関わることを確かめた。ここまでは「自己を知る」という独立の関係を置かずに示せる。@P@
二つの作用はともに観念8と反省観念219の組になる。したがって、その組だけを入力にして、どちらの作用だったかを常に判定することはできない。この限界は、変状とその反省を通じて自己を知ることと両立する。@P@
{\footnotesize\texttt{\detokenize{SelfAwarenessScope.lean / II23OwnReflectedAffectionWitness}}}@P@
{\footnotesize\texttt{\detokenize{CompositeRecallInventory.lean / compositeII23NoOperationDecoderFromPerceptAndReflection}}}@P@
'''.replace('@P@',chr(92)+'par')
    text=text.replace(anchor,anchor+'\n'+extra)
path.write_text(text)
path=here/'translation-source/II/Ethica-Part-II-JA-Proof-Trees-Working.tex'
text=path.read_text()
anchor=r'{\footnotesize\texttt{\detokenize{ThroughIIConstitution.II24}}}\par'
label='ExplanatoryAccessRepair.lean / singleRequiredCoordinateSuffices'
if label not in text:
    assert text.count(anchor)==1
    extra=r'''
\Needspace{10\baselineskip}\textbf{部分の交換を保ったまま、一つの原因だけを補う}@P@
身体4の部分108で、位置を占める小部分が入れ替わっても組織の形は保たれる。さらに、108を表す観念の有限な先行原因は109を表す観念の様態である。これらを変えず、全体の一次観念4から参照できる原因に109だけを加えた。@P@
この比較では、部分108について指定された必要原因をすべて参照でき、欠けた原因はなくなる。部分112については別の原因113が欠けたままである。したがって部分の交換が可能であることだけでは、全体の観念にその部分の説明が欠けるとはいえない。ここで満たしたのは特定の部分を説明する条件であって、定義4の十全な観念を判定したのではない。@P@
{\footnotesize\texttt{\detokenize{ExplanatoryAccessRepair.lean / singleRequiredCoordinateSuffices}}}@P@
{\footnotesize\texttt{\detokenize{CompositeRecallInventory.lean / compositeII24SelectiveRepairOfPartHistory}}}@P@
'''.replace('@P@',chr(92)+'par')
    text=text.replace(anchor,anchor+'\n'+extra)
path.write_text(text)
path=here/'translation-source/II/Ethica-Part-II-JA-Proof-Trees-Working.tex'
text=path.read_text()
anchor=r'{\footnotesize\texttt{\detokenize{ThroughIIConstitution.II25ForAnyPercept}}}\par'
label='CompositeRecallInventory.lean / compositeII25SamePerceptOneExternalExplanationRepaired'
if label not in text:
    assert text.count(anchor)==1
    extra=r'''
\Needspace{10\baselineskip}\textbf{同じ変状観念でも、二つの外物の説明は違いうる}@P@
変状観念8に外物108と120の両方が含まれ、両方に独立の有限原因がある。変状や因果関係を変えず、その観念から参照できる原因に121だけを加えた。すると外物120については指定した必要原因が揃うが、外物108については原因109が欠けたままである。@P@
外物が変状観念に含まれることと、その外物についての説明が尽くされることは別である。また、外物120に限って説明条件が揃うようにしても、観念8は定義4の条件を満たさない。ここでは特定の対象を説明できることと、観念そのものの十全性を分けている。@P@
{\footnotesize\texttt{\detokenize{CompositeRecallInventory.lean / compositeII25SamePerceptOneExternalExplanationRepaired}}}@P@
'''.replace('@P@',chr(92)+'par')
    text=text.replace(anchor,anchor+'\n'+extra)
path.write_text(text)
path=here/'translation-source/II/Ethica-Part-II-JA-Proof-Trees-Working.tex'
text=path.read_text()
anchor=r'{\footnotesize\texttt{\detokenize{ThroughIIConstitution.II26c}}}\par'
label='CompositeRecallInventory.lean / compositeII26cSameHistoricalPerceptBeforeAndAfterAccessRepair'
if label not in text:
    assert text.count(anchor)==1
    extra=r'''
\Needspace{11\baselineskip}\textbf{かつての作用・当座の提示・外物の説明を分ける}\par
共通モデルでは、外物120が身体4の作用に関わり、かつ観念8がそれを表す履歴は、二つの時点のうち早い方にだけある。遅い時点では120は現に存在しないが、同じ観念8によって現前するものとして提示される。外物120が身体のある作用の原因だということは、身体そのものの存在原因だということではない。\par
命題26の系との照合では、この履歴と当座の不在を変えず、観念8から原因121への参照だけを加えた。すると120に限った説明の不足はなくなる。したがって、当の変状を通じて提示されることだけでは、指定した説明が不足するとはいえない。定義4の意味で観念8が十全だという判定ではない。\par
{\footnotesize\texttt{\detokenize{CompositeRecallInventory.lean / compositeII26ExactSourceForAbsent120}}}\par
{\footnotesize\texttt{\detokenize{CompositeRecallInventory.lean / compositeII26cSameHistoricalPerceptBeforeAndAfterAccessRepair}}}\par
'''
    text=text.replace(anchor,anchor+'\n'+extra)
path.write_text(text)
path=here/'translation-source/II/Ethica-Part-II-JA-Proof-Trees-Working.tex'
text=path.read_text()
anchor=r'{\footnotesize\texttt{\detokenize{ThroughIIConstitution.II27}}}\par'
label='CompositeRecallInventory.lean / compositeII27FormalPredecessorDoesNotForceExplanatoryGap'
if label not in text:
    assert text.count(anchor)==1
    extra=r'''
\Needspace{11\baselineskip}\textbf{自己身体の説明を補っても、直接知覚にはならない}\par
原文は、身体を別様にも変状しうる個体として考える段で、命題25の証明を参照する。共通モデルでは、自分の身体4を表す一次観念に形式上の先行原因があることを保ち、当の変状観念8から参照できる原因に6だけを加えた。\par
その結果、身体4に限って指定した説明条件は満たされるが、人間3が身体4を直接に知ることにはならない。一次観念の側に先行原因があるという事実だけでは、その原因が変状観念から参照できないことは出ない。また、観念の様態の因果は、表象された個物6が身体4の存在原因だという意味ではない。\par
{\footnotesize\texttt{\detokenize{CompositeRecallInventory.lean / compositeII27FormalPredecessorDoesNotForceExplanatoryGap}}}\par
'''
    text=text.replace(anchor,anchor+'\n'+extra)
path.write_text(text)
path=here/'translation-source/II/Ethica-Part-II-JA-Proof-Trees-Working.tex'
text=path.read_text()
anchor=r'{\footnotesize\texttt{\detokenize{ThroughIIConstitution.II28}}}\par'
label='compositeII28DistinctPartStillLacksPremiseAfterOwnAndExternalRepair'
if label not in text:
    assert text.count(anchor)==1
    extra=r'''
\Needspace{11\baselineskip}\textbf{外物の説明を補っても、身体部分の説明は欠けうる}\par
身体4が外物120と共同で作用する事例を固定する。同じ変状観念8について、身体4を説明するための原因6と外物120を説明するための原因121への参照を加えると、この二つについて指定した説明条件は揃う。しかし、身体4の一部分108に必要な原因109は、当の観念にはなお与えられていない。\par
ここでは、観念が結論を伝える対象すべてについて必要な理由が揃うことを明晰・判明の条件に含めている。この読みでは、外物についての不足を補っても、部分については前提なしの結論が残る。命題24に由来する部分の経路と、命題25に由来する外物の経路を同一視しない。\par
{\footnotesize CompositeRecallInventory.lean}\\
{\footnotesize\texttt{compositeII28DistinctPartStillLacksPremiseAfterOwnAndExternalRepair}}\par
'''
    text=text.replace(anchor,anchor+'\n'+extra)
path.write_text(text)
path=here/'translation-source/II/Ethica-Part-II-JA-Proof-Trees-Working.tex'
text=path.read_text()
anchor=r'{\footnotesize\texttt{\detokenize{ThroughIIConstitution.II29}}}\par'
label='compositeII29SameTrueReflectionNeedsAccessTransfer'
if label not in text:
    assert text.count(anchor)==1
    extra=r'''
\Needspace{11\baselineskip}\textbf{同じ反省でも、説明の根拠が伝わるとは限らない}\par
人間3が元の変状観念8と反省観念219をともに知覚し、後者が前者の形式的様態を対象とすることを固定した。基準となる事例では、身体4と精神の説明に共通して必要とした原因6を、どちらの観念からも参照できない。\par
原因6への参照を元の観念だけに加えると、反省観念には不足が残る。逆に、反省観念だけに加えると、元の観念の不足は残る。したがって、この参照関係を結びつけるには、反省が成り立つだけでは足りない。ここで検査したのは同じ説明根拠への参照であって、観念全体の十全性ではない。\par
{\footnotesize CompositeRecallInventory.lean}\\
{\footnotesize\texttt{compositeII29SameTrueReflectionNeedsAccessTransfer}}\par
'''
    text=text.replace(anchor,anchor+'\n'+extra)
path.write_text(text)
path=here/'translation-source/II/Ethica-Part-II-JA-Proof-Trees-Working.tex'
text=path.read_text()
anchor=r'{\footnotesize\texttt{\detokenize{ThroughIIConstitution.II29c}}}\par'
label='compositeII29cIsolationFlagNotNeededForFixedEncounter'
if label not in text:
    assert text.count(anchor)==1
    extra=r'''
\Needspace{9\baselineskip}\textbf{単独で考える条件は、現行証明では使われない}\par
現行の形式証明から、単独で考えるという条件を除いても同じ結論が従う。共通モデルで、身体4と外物120の出会いを固定し、単独の条件が成立しないと指定しても、同じ知覚・反省と三種類の説明の不足を得た。\par
これは現行証明が区別していない範囲を示す。単独でないことは、備考が述べるように、複数の事物の一致・相違・対立を実際に比較していることではない。\par
{\footnotesize\texttt{OrdinaryOrderIndependence.lean / II29cWithoutIsolationFlag}}\par
{\footnotesize\texttt{compositeII29cIsolationFlagNotNeededForFixedEncounter}}\par
'''
    text=text.replace(anchor,anchor+'\n'+extra)
path.write_text(text)
path=here/'translation-source/II/Ethica-Part-II-JA-Proof-Trees-Working.tex'
text=path.read_text()
anchor=r'{\footnotesize\texttt{\detokenize{ThroughIIConstitution.II30}}}\par'
label='compositeII30ActualChainReaches112WithoutFixingEndpoint'
if label not in text:
    assert text.count(anchor)==1
    extra=r'''
\Needspace{11\baselineskip}\textbf{身体の存在を説明することと、持続の終わりを知ること}\par
共通モデルの身体4について、第一部命題28の作用状態の列をたどると、先行する個物は108、その一つ前は112である。108は身体4の存在原因でもあるが、存在原因であることから持続の終点を定めることは従わない。ここでは、身体が一定の区間に存在することと、何がその終点を定めるかを区別する。\par
同じ変状観念8から原因6を参照できるようにしても、身体の持続を説明するために指定した原因112は欠けたままである。112への参照も加えると、このモデルで指定した持続の説明条件は揃う。それは実際の終了時点を予測したことでも、因果の全系列を説明したことでもない。\par
{\footnotesize CompositeRecallInventory.lean}\\
{\footnotesize\texttt{compositeII30ActualChainReaches112WithoutFixingEndpoint}}\par
'''
    text=text.replace(anchor,anchor+'\n'+extra)
path.write_text(text)
path=here/'translation-source/II/Ethica-Part-II-JA-Proof-Trees-Working.tex'
text=path.read_text()
anchor=r'{\footnotesize\texttt{\detokenize{ThroughIIConstitution.II31c}}}\par'
label='compositeII31cTemporalAbsenceDoesNotRequireDifferentOrder'
if label not in text:
    assert text.count(anchor)==1
    extra=r'''
\Needspace{11\baselineskip}\textbf{同じ秩序に従うことと、時間のうちに変わること}\par
外物120の本性を含む当の変状観念8に、原因121への参照を加えると、外物そのものについて指定した説明条件は揃う。それでも持続の説明に必要な原因124への参照はなく、124も加えたとき初めて、この例で指定した持続の説明条件が揃う。\par
この不足は、同じ神的秩序を共有する事例どうしで外物120の存在と作用の規定が一致することと両立する。他方、一つの事例の時間内では、120は早い時点に存在し、遅い時点には不在である。しかもその遅い時点にも、当の観念は120を現前するものとして提示する。事例どうしで規定が違わないことと、時間を通じて存在し続けることは別である。\par
{\footnotesize CompositeRecallInventory.lean}\\
{\footnotesize\texttt{compositeII31cTemporalAbsenceDoesNotRequireDifferentOrder}}\par
'''
    text=text.replace(anchor,anchor+'\n'+extra)
path.write_text(text)
path=here/'translation-source/II/Ethica-Part-II-JA-Proof-Trees-Working.tex'
text=path.read_text()
anchor=r'{\footnotesize\texttt{\detokenize{ThroughIIConstitution.II32}}}\par'
label='compositeII32ComparatorRetainsExactCausalMatch'
if label not in text:
    assert text.count(anchor)==1
    extra=r'''
\Needspace{10\baselineskip}\textbf{対象との一致と、観念が真であること}\par
同じ観念8について、表す対象、因果の対応、および対象との一致を固定して比較した。真であるという判定から観念8だけを除いても、第一部公理6と、形式化した第一部の原文層の条件は保たれる。公理6は真であることから対象との一致を要求するが、一致から真であることを導く規則ではないからである。\par
したがって、この比較で不足するのは因果の対応ではなく、神に完全に関係づけられた観念について、一致から真に進む規則である。これは公理6の形式化を検査する比較であって、観念8が対象と食い違うと示したものではない。\par
{\footnotesize CompositeRecallInventory.lean}\\
{\footnotesize\texttt{compositeII32ComparatorRetainsExactCausalMatch}}\par
'''
    text=text.replace(anchor,anchor+'\n'+extra)
path.write_text(text)
path=here/'translation-source/II/Ethica-Part-II-JA-Proof-Trees-Working.tex'
text=path.read_text()
anchor=r'{\footnotesize\texttt{\detokenize{ThroughIIConstitution.II33}}}\par'
label='compositeII33FalsePresentationCandidateFailsOnlyDisagreement'
if label not in text:
    assert text.count(anchor)==1
    extra=r'''
\Needspace{11\baselineskip}\textbf{誤った判断を担うものが実在しても、それが誤りの形とは限らない}\par
外物120がすでに不在なのに眼前にあるものとして判断される例で、当の変状観念8の様態は実在する。神に完全に関係づけて考える範囲にも入る。ところが、変状観念自体は、外物120の現在の存在ではなく、自らが表す対象と一致している。この様態は、誤った判断を担ってはいるが、対象との不一致を必要とする「誤りの積極的な形」の候補にはならない。\par
命題32の比較で観念8の真の判定を外しても、この一致は残る。誤った判断が実際にあること、観念を真と判定しないこと、観念の対象との不一致は区別しなければならない。\par
{\footnotesize CompositeRecallInventory.lean}\\
{\footnotesize\texttt{compositeII33FalsePresentationCandidateFailsOnlyDisagreement}}\par
'''
    text=text.replace(anchor,anchor+'\n'+extra)
path.write_text(text)
path=here/'translation-source/II/Ethica-Part-II-JA-Proof-Trees-Working.tex'
text=path.read_text()
anchor=r'{\footnotesize\texttt{\detokenize{ThroughIIConstitution.II34}}}\par'
label='compositeII34ActualAdequateSeedNeedsAdmissionToRestrictedScope'
if label not in text:
    assert text.count(anchor)==1
    extra=r'''
\Needspace{10\baselineskip}\textbf{精神にとって十全である観念に、命題32を適用できる条件}\par
人間3が知覚する実際の共通観念を固定した。その観念が十全であり、その精神に帰属し、真であることは変えず、神による完全な説明の範囲から、その観念だけを除く比較を作った。残った範囲では、命題32が用いる因果の対応と、一致から真に進む規則が成り立つ。\par
それでも当の観念にはその経路を適用できない。第二部命題11の系で確認した精神への帰属と、命題32を適用するための範囲に入ることをつなぐ条件が要る。観念が偽になったことを示す例ではない。\par
{\footnotesize CompositeRecallInventory.lean}\\
{\footnotesize\texttt{compositeII34ActualAdequateSeedNeedsAdmissionToRestrictedScope}}\par
'''
    text=text.replace(anchor,anchor+'\n'+extra)
path.write_text(text)
path=here/'translation-source/II/Ethica-Part-II-JA-Proof-Trees-Working.tex'
text=path.read_text()
anchor=r'{\footnotesize\texttt{\detokenize{ThroughIIConstitution.II35}}}\par'
label='compositeII35FalsityPartitionNeedsPerceivedCorrectionExclusion'
if label not in text:
    assert text.count(anchor)==1
    extra=r'''
\Needspace{11\baselineskip}\textbf{訂正のための観念を知覚することと、当の判断で使うこと}\par
外物120が不在でも眼前にあるとする同じ判断を保ち、その人がすでに指定された訂正観念120を知覚する、という条件だけを加えた。元の変状観念8も知覚され、観念自体の対象との一致は失われない。したがって、誤って判断していても、訂正観念を知覚していないとは限らない。\par
現行の三分岐は、積極的な誤りの形、全く知らないこと、訂正観念を知覚していない不完全な判断を区別する。この比較では三つとも成立しない。訂正の根拠が「当の判断に用いられない」という欠如を、「当人に全く知覚されない」ことと区別する必要がある。比較では後者だけを変更し、訂正が実際に判断を改める条件は加えていない。\par
{\footnotesize CompositeRecallInventory.lean}\\
{\footnotesize\texttt{compositeII35FalsityPartitionNeedsPerceivedCorrectionExclusion}}\par
'''
    text=text.replace(anchor,anchor+'\n'+extra)
path.write_text(text)
path=here/'translation-source/II/Ethica-Part-II-JA-Proof-Trees-Working.tex'
text=path.read_text()
anchor=r'{\footnotesize\texttt{\detokenize{ThroughIIConstitution.II36}}}\par'
label='compositeII36CausalInvarianceDoesNotExcludeMarkedFalsity'
if label not in text:
    assert text.count(anchor)==1
    extra=r'''
\Needspace{11\baselineskip}\textbf{同じ因果の必然性から、判断の正しさは決まらない}\par
外物120を現前すると判断する観念8と、別の十全な観念を比べた。どちらの様態についても、同じ秩序に属する二つの事例の間で存在と作用の規定が一致することを保った。観念8自体が真であることと、外物への判断が誤っていることも変えていない。\par
比較では、その誤った判断を完全な範囲に入れたとみなす印だけを加えた。それでも観念8を神に完全に関係づける条件は保たれるが、完全な判断が誤りを含まないという規則は成立しなくなる。因果が同じであることや、観念を神に関係づけられることだけでは、その判断で必要な根拠を用いたとは言えない。\par
{\footnotesize CompositeRecallInventory.lean}\\
{\footnotesize\texttt{compositeII36CausalInvarianceDoesNotExcludeMarkedFalsity}}\par
'''
    text=text.replace(anchor,anchor+'\n'+extra)
path.write_text(text)
path=here/'translation-source/II/Ethica-Part-II-JA-Proof-Trees-Working.tex'
text=path.read_text()
anchor=r'{\footnotesize\texttt{\detokenize{ThroughIIConstitution.II37}}}\par'
label='compositeII37EvenDistinctSharedCoordinateCanBeIntrinsicallyInseparable'
if label not in text:
    assert text.count(anchor)==1
    extra=r'''
\Needspace{9\baselineskip}\textbf{共通の特徴を表す座標が別でも、構想を分けられるとは限らない}\par
延長をもつ身体とその部分に共通の特徴を、身体4とは別の座標8で表す比較を作った。特徴が共通である範囲は変えていない。それでも、内在的な事例すべてで、身体4と座標8の存在条件と構想条件はそれぞれ一致する。定義2の双方向の依存を満たし、身体4を欠いたまま別の身体を構想する事例も得られない。\par
ここで切り分けたのは、座標が異なることと、一方を他方なしに構想できることの違いである。このモデルが定義2の形式条件を満たすことは、原文がこの共通の特徴を身体4の本質とすることを意味しない。\par
{\footnotesize CompositeRecallInventory.lean}\\
{\footnotesize\texttt{compositeII37EvenDistinctSharedCoordinateCanBeIntrinsicallyInseparable}}\par
'''
    text=text.replace(anchor,anchor+'\n'+extra)
path.write_text(text)
path=here/'translation-source/II/Ethica-Part-II-JA-Proof-Trees-Working.tex'
text=path.read_text()
anchor=r'{\footnotesize\texttt{\detokenize{ThroughIIConstitution.II38}}}\par'
label='compositeII38ExactMarkTransferFailsIfAffectionIsNewReadout'
if label not in text:
    assert text.count(anchor)==1
    extra=r'''
\Needspace{10\baselineskip}\textbf{共通の特徴を含むことと、それを十全に捉えること}\par
同じ共通の特徴4について、もとの変状観念8を知覚することも、そこから区別された十全な共通観念を知覚することも保った。そのうえで、変状観念8も「共通の特徴を捉える」と分類する比較を作った。分類を広げても、変状観念8には十全性に必要な標識が欠けたままである。\par
このため、共同作用から共通観念を得ることと、同じ特徴に関わるとされた別の観念にも十全性が移ることとは別である。後者には、共通観念が持つ内的標識を、別の観念も保つという条件が要る。\par
{\footnotesize CompositeRecallInventory.lean}\\
{\footnotesize\texttt{compositeII38ExactMarkTransferFailsIfAffectionIsNewReadout}}\par
'''
    text=text.replace(anchor,anchor+'\n'+extra)
path.write_text(text)
path=here/'translation-source/II/Ethica-Part-II-JA-Proof-Trees-Working.tex'
text=path.read_text()
anchor=r'{\footnotesize\texttt{\detokenize{ThroughIIConstitution.II38c}}}\par'
label='CommonNotionScope.lean / II38cWithoutReadoutTransfer'
if label not in text:
    assert text.count(anchor)==1
    extra=r'''
\Needspace{10\baselineskip}\textbf{共通観念が一つあることと、別の観念にも十全性が移ること}\par
万人に共通するのは、同じ特徴について十全な観念が各人に一つは得られることだ。同じ数的な観念を全員が持つことや、その特徴に関わる観念がすべて十全になることは、この系の結論に含まれない。\par
別証では、身体の共通な延長、本人がその特徴を通じる実際の変状を知覚すること、およびそこから共通観念を取り出す際の標識の保存を使う。取り出した観念とは別の任意の観念へ標識を移す条件は使わない。\par
{\footnotesize\texttt{CommonNotionScope.lean / II38cWithoutReadoutTransfer}}\par
'''
    text=text.replace(anchor,anchor+'\n'+extra)
path.write_text(text)
path=here/'translation-source/II/Ethica-Part-II-JA-Proof-Trees-Working.tex'
text=path.read_text()
anchor=r'{\footnotesize\texttt{\detokenize{ThroughIIConstitution.II39}}}\par'
label='compositeII39LocalProjectionSurvivesSelectiveExternalExplanationRepair'
if label not in text:
    assert text.count(anchor)==1
    extra=r'''
\Needspace{10\baselineskip}\textbf{一部の外部物体に共通する特徴と、当の作用を通じた知覚}\par
身体4と外物120だけを対象にしても、共通の特徴4が各物体の部分と全体に等しくあるという条件は成立する。ただし、これはその特徴がこの二者だけに固有であるという主張ではない。この例の特徴は、より広い身体の範囲にも共通する。\par
外物120が実際にその特徴を通じて身体4を変状させる事例で、当の精神は変状観念8と、特徴4を捉える十全な共通観念をともに知覚する。外物120についての変状観念の説明を補っても、同じ共通観念が得られる。外物の説明が足りることを、その特徴についての十全性の条件にしていない。\par
{\footnotesize CompositeRecallInventory.lean}\\
{\footnotesize\texttt{\detokenize{compositeII39LocalProjectionSurvivesSelectiveExternalExplanationRepair}}}\par
'''
    text=text.replace(anchor,anchor+'\n'+extra)
path.write_text(text)
path=here/'translation-source/II/Ethica-Part-II-JA-Proof-Trees-Working.tex'
text=path.read_text()
anchor=r'{\footnotesize\texttt{\detokenize{ThroughIIConstitution.II39c}}}\par'
label='compositeII39cTwoAdequateIdeasButNoSecondOperativeFeature'
if label not in text:
    assert text.count(anchor)==1
    extra=r'''
\Needspace{8\baselineskip}\textbf{十全な観念を逆に数えても、共通の性質の数は出ない}\par
同じ事例で、命題39による十全な共通観念と、そこから命題40で導かれた別の十全な観念を、同一人物が知覚する。だが、この比較で身体4と外物120の共同作用を介する共通の性質は特徴4だけである。十全な観念が二つあることは、作用を介する共通の性質が二つあることを意味しない。\par
{\footnotesize CompositeRecallInventory.lean}\\
{\footnotesize\texttt{\detokenize{compositeII39cTwoAdequateIdeasButNoSecondOperativeFeature}}}\par
'''
    text=text.replace(anchor,anchor+'\n'+extra)
path.write_text(text)
path=here/'translation-source/II/Ethica-Part-II-JA-Proof-Trees-Working.tex'
text=path.read_text()
text=text.replace('対象にできる共通の性質ごとに命題39を使う。一つの概念観念が別々の性質を同じ標識で指さないという補完が要る。原文の「いっそう適する」を測る心理的な尺度ではない。',
                  '当の身体が実際にその性質を通じて変状する事例を各性質について取り、命題39で十全な観念を得る。相異なる性質から得た観念を別々に数えるには、一つの観念が異なる二つの性質に対応しないという条件が要る。この有限下限は、原文の「いっそう適する」を測る心理的尺度ではない。')
path.write_text(text)
path=here/'translation-source/II/Ethica-Part-II-JA-Proof-Trees-Working.tex'
text=path.read_text()
anchor=r'{\footnotesize\texttt{\detokenize{ThroughIIConstitution.II40}}}\par'
label='compositeII40ExactMarkPreservationFailsInComparingVocabulary'
if label not in text:
    assert text.count(anchor)==1
    extra=r'''
\Needspace{10\baselineskip}\textbf{同じ精神への帰属と、結論が十全である根拠}\par
共通観念から別の観念へ進む同じ導出について、出発点の十全性、また結論がその精神に帰属し知覚されることを保ち、結論だけから定義4の内在的標識を外した。第二部の原文層の条件はそのまま満たされるが、当の導出に標識の保存を要求する補完は満たせない。\par
この比較で保ったのは現在の形式化で指定した導出の範囲である。原文にいう「ただ人間精神の本質を構成するかぎりで神が原因である」を、結論のすべての標識を説明するという強い意味で採るなら、その意味の因果を保ったという主張ではない。\par
{\footnotesize CompositeRecallInventory.lean}\\
{\footnotesize\texttt{\detokenize{compositeII40ExactMarkPreservationFailsInComparingVocabulary}}}\par
'''
    text=text.replace(anchor,anchor+'\n'+extra)
path.write_text(text)
path=here/'translation-source/II/Ethica-Part-II-JA-Proof-Trees-Working.tex'
text=path.read_text()
anchor=r'{\footnotesize\texttt{\detokenize{ThroughIIConstitution.II41}}}\par'
label='compositeII41ExactAdequacyBridgeFailsDespiteTruthInComparingVocabulary'
if label not in text:
    assert text.count(anchor)==1
    extra=r'''
\Needspace{10\baselineskip}\textbf{共通観念から出たという分類だけでは、十全性までは出ない}\par
命題40の比較で内在的標識を外した観念も、その由来だけで分類すれば第二種に入る。その観念が知覚され、真であることも変わらないが、十全性は得られない。したがって、由来だけから十全性を取り出す補完は、この比較には載らない。これは命題41の「真である」という結論への反例ではない。\par
原文は命題40の備考2を受け、第二種・第三種に属する観念は十全だという分類を使ってから命題34を適用する。その分類を認める局所判定は変わらない。命題40から引き継ぐ条件を、ここで新しい不足として数えない。\par
{\footnotesize CompositeRecallInventory.lean}\\
{\footnotesize\texttt{\detokenize{compositeII41ExactAdequacyBridgeFailsDespiteTruthInComparingVocabulary}}}\par
'''
    text=text.replace(anchor,anchor+'\n'+extra)
path.write_text(text)
path=here/'translation-source/II/Ethica-Part-II-JA-Proof-Trees-Working.tex'
text=path.read_text()
anchor=r'{\footnotesize\texttt{\detokenize{ThroughIIConstitution.II42}}}\par'
label='compositeII42CoexistingSignRouteDoesNotCancelIndependentDiscrimination'
if label not in text:
    assert text.count(anchor)==1
    extra=r'''
\Needspace{9\baselineskip}\textbf{第一種の由来が加わっても、第二種の根拠は失われない}\par
すでに共通観念から導かれている同じ観念に、「記号から得た」という分類も付けられる比較を作った。認識の種類と真偽の区別をつなぐすべての補完はそのまま満たされる。その観念で真偽を区別できる根拠は第二種の経路であり、記号から得たという分類はそれを打ち消さない。一方、第二種の経路をもたない変状観念では、依然として真偽を区別できない。\par
この比較が示すのは分類の両立であって、記号だけによって真偽を区別できることではない。\par
{\footnotesize CompositeRecallInventory.lean}\\
{\footnotesize\texttt{\detokenize{compositeII42CoexistingSignRouteDoesNotCancelIndependentDiscrimination}}}\par
'''
    text=text.replace(anchor,anchor+'\n'+extra)
path.write_text(text)
path=here/'translation-source/II/Ethica-Part-II-JA-Proof-Trees-Working.tex'
text=path.read_text()
anchor=r'{\footnotesize\texttt{\detokenize{ThroughIIConstitution.II43}}}\par'
label='compositeII43TrueAdequateReflectionNeedNotBeAccessibleToSameMind'
if label not in text:
    assert text.count(anchor)==1
    extra=r'''
\Needspace{10\baselineskip}\textbf{真な反省観念があることと、本人がそれを知ること}\par
本人が知覚する真で十全な観念について、その形式的様態を対象とする反省観念を保った。この反省観念は有限な様態として神のうちにあり、それ自体が真で十全である。当の精神への帰属と知覚だけを取り除いても、元の真な観念の知覚、第二部の原文層、および帰属と知覚の同値は成立する。この例では同じ対象を持つ別の反省観念に替えても知覚は得られない。\par
原文の「同じ仕方で」を「まさに当の精神を構成するかぎりで」と読むなら、この比較が欠くのはその条件である。命題20を一般に適用して反省観念の存在を得るだけでは、その条件までは出ない。\par
{\footnotesize CompositeRecallInventory.lean}\\
{\footnotesize\texttt{\detokenize{compositeII43TrueAdequateReflectionNeedNotBeAccessibleToSameMind}}}\par
'''
    text=text.replace(anchor,anchor+'\n'+extra)
path.write_text(text)
path=here/'translation-source/II/Ethica-Part-II-JA-Proof-Trees-Working.tex'
text=path.read_text()
anchor=r'{\footnotesize\texttt{\detokenize{ThroughIIConstitution.II44}}}\par'
label='compositeII44SameExistenceBridgeDoesNotFixTheEssenceCase'
if label not in text:
    assert text.count(anchor)==1
    extra=r'''
\Needspace{9\baselineskip}\textbf{存在を捉える場合の規則は、本質を捉える場合を決めない}\par
第二種に属する同じ真の観念を保った。この観念が捉えるのは個物6の存在ではなく本質である。存在を対象とする観念について必然性の判定がすべて一致し、現行の補完をともに満たす二つの解釈でも、この本質の観念を必然的なものとして捉えるかどうかは異なる。\par
ここで検査したのは命題41・第一部公理6・第一部命題29を結ぶ現行の存在経路の範囲である。個物の本質が必然でないという結論でも、理性が存在だけを捉えるという結論でもない。\par
{\footnotesize CompositeRecallInventory.lean}\\
{\footnotesize\texttt{\detokenize{compositeII44SameExistenceBridgeDoesNotFixTheEssenceCase}}}\par
'''
    text=text.replace(anchor,anchor+'\n'+extra)
path.write_text(text)
path=here/'translation-source/II/Ethica-Part-II-JA-Proof-Trees-Working.tex'
text=path.read_text()
anchor=r'{\footnotesize\texttt{\detokenize{ThroughIIConstitution.II44c1}}}\par'
label='compositeII44c1DelayedPresentationIsNotItsExistenceTarget'
if label not in text:
    assert text.count(anchor)==1
    extra=r'''
\Needspace{9\baselineskip}\textbf{現前するものと、観念が直接の対象とするもの}\par
後の時点で外物108と120はどちらも不在だが、同じ変状観念8によって現前する。観念8が直接の対象とするのは様態8の存在であり、外物108や120の存在ではない。そのため、外物の存在を直接の対象にすることを求める現行の系の証明を、この変状観念にそのまま適用できない。\par
これは現前と直接の対象の違いを確かめた事例である。備考にあるように同じ時刻に向けて二つの像を交互に思い浮かべることは、二つの外物が現前することだけからは出ない。\par
{\footnotesize CompositeRecallInventory.lean}\\
{\footnotesize\texttt{\detokenize{compositeII44c1DelayedPresentationIsNotItsExistenceTarget}}}\par
'''
    text=text.replace(anchor,anchor+'\n'+extra)
path.write_text(text)
path=here/'translation-source/II/Ethica-Part-II-JA-Proof-Trees-Working.tex'
text=path.read_text()
anchor=r'\deltaaudit{連想と時間を介した想像の揺れ。命題44の定理と別の説明。}'
label='compositeII44c1ScholiumJointPresenceDoesNotSupplyTwoRecallDates'
if label not in text:
    assert text.count(anchor)==1
    extra=r'''
\Needspace{9\baselineskip}\textbf{同じ時点での現前と、同じ時刻に向けた像の交替}\par
記録された後の時点では外物120と108がともに現前し、二つの外物が関わる身体作用も区別できる。120が手がかりとなり108を思い出す経路はあるが、この想起が登録される時点は一つだけである。したがって、この事例は同じ朝の手がかりからその日の夕方に向けて異なる像が交互に出るという備考の例を、異なる想起時点の記録としては実現していない。\par
同じ時点の内部で像が交替しうることまで否定してはいない。ここで確認できるのは、記録の時点数と、現前する像の数が別だという点である。\par
{\footnotesize CompositeRecallInventory.lean}\\
{\footnotesize\texttt{\detokenize{compositeII44c1ScholiumJointPresenceDoesNotSupplyTwoRecallDates}}}\par
'''
    text=text.replace(anchor,anchor+'\n'+extra)
path.write_text(text)
path=here/'translation-source/II/Ethica-Part-II-JA-Proof-Trees-Working.tex'
text=path.read_text()
anchor=r'{\footnotesize\texttt{\detokenize{ThroughIIConstitution.II44c2CommonRoute}}}\par'
label='compositeII44c2SameSeedDoesNotDischargeCommonNonessentiality'
if label not in text:
    assert text.count(anchor)==1
    extra=r'''
\Needspace{10\baselineskip}\textbf{十全な共通観念があっても、個物の本質でないとは限らない}\par
同じ人が、すべての身体に共通とされた特徴4の観念を知覚し、その観念は十全である。だが現行モデルは特徴4と身体4を同じ対象としているため、定義2の相互依存は身体4について成り立つ。「どの個物の本質でもない」という第二の経路の条件は満たせない。特徴に別の番号を振るだけでも、構想の切り離しが得られない場合がある（命題37の比較）。\par
この同じ観念を第五部命題29の再構成で永遠の相のもとに置くことはできるが、それは第二部のこの証明の欠けた条件を埋める根拠ではない。\par
{\footnotesize CompositeRecallInventory.lean}\\
{\footnotesize\texttt{\detokenize{compositeII44c2SameSeedDoesNotDischargeCommonNonessentiality}}}\par
'''
    text=text.replace(anchor,anchor+'\n'+extra)
path.write_text(text)
path=here/'translation-source/II/Ethica-Part-II-JA-Proof-Trees-Working.tex'
text=path.read_text()
anchor=r'{\footnotesize\texttt{\detokenize{ThroughIIConstitution.II45}}}\par'
label='compositeII45ExactAttributeBridgeFailsInRestrictedConceptReading'
if label not in text:
    assert text.count(anchor)==1
    extra=r'''
\Needspace{9\baselineskip}\textbf{神がその属性のもとで原因であることと、観念が属性を含むこと}\par
身体4の存在と本質を捉える同じ観念について、神が延長のもとで身体4の形式因であること、およびその身体を知ることが神の認識に依存することを保った。観念自身に延長の概念を含むとする条件だけを外すと、これらの根拠はそのままだが、属性についての補完は成立しない。\par
第一部公理4の現在の式は、結果の認識が原因の認識に依存すると述べる。原因をその属性のもとで認識することまで含めて読むなら、それはここで保った条件より強い。\par
{\footnotesize CompositeRecallInventory.lean}\\
{\footnotesize\texttt{\detokenize{compositeII45ExactAttributeBridgeFailsInRestrictedConceptReading}}}\par
'''
    text=text.replace(anchor,anchor+'\n'+extra)
path.write_text(text)
path=here/'translation-source/II/Ethica-Part-II-JA-Proof-Trees-Working.tex'
text=path.read_text()
anchor=r'{\footnotesize\texttt{\detokenize{ThroughIIConstitution.II46}}}\par'
label='compositeII46ExactPartWholeBridgeFailsInRestrictedCommonVocabulary'
if label not in text:
    assert text.count(anchor)==1
    extra=r'''
\Needspace{9\baselineskip}\textbf{各観念が神の本質を含むことと、同じ性質が部分と全体にあること}\par
身体4と、その部分108を対象に命題45をそれぞれ適用すると、どちらの観念も神の永遠で無限の本質を含む。次に、身体4と外物120の双方に特徴4があることを保ち、その特徴を持つものから部分108を外した。神の本質を含むという二つの判定は変わらないが、特徴4が部分と全体に等しくあるという補完は成り立たない。\par
ここで保ったのは二つの観念それぞれについての命題45の判定である。部分と全体で神の本質を認識させる性質が同一だと読むなら、それは追加の条件である。\par
{\footnotesize CompositeRecallInventory.lean}\\
{\footnotesize\texttt{\detokenize{compositeII46ExactPartWholeBridgeFailsInRestrictedCommonVocabulary}}}\par
'''
    text=text.replace(anchor,anchor+'\n'+extra)
path.write_text(text)
path=here/'translation-source/II/Ethica-Part-II-JA-Proof-Trees-Working.tex'
text=path.read_text()
anchor=r'{\footnotesize\texttt{\detokenize{ThroughIIConstitution.II47}}}\par'
label='compositeII47ActualAffectionPerceptSuppliesItsOwnII45Input'
if label not in text:
    assert text.count(anchor)==1
    extra=r'''
\Needspace{10\baselineskip}\textbf{すでに知覚している変状観念を起点にする別経路}\par
この事例では、知覚されている変状観念8が、現実に存在する有限な様態8を直接の対象とする。そのため、変状観念8自身について命題45を適用し、同じ観念を命題46の変状の知覚にも使える。この経路では身体4の一次観念を命題45の別の入力として用意せずに、同じ十全な共通観念を得る。\par
観念8が直接に捉える存在は様態8であり、そこに現前する外部物体108・120の存在ではない。原文が挙げる自己・自己身体・外部物体の知覚をすべて再現したわけではなく、ここで指定した一つの変状からの経路である。\par
{\footnotesize CompositeRecallInventory.lean}\\
{\footnotesize\texttt{\detokenize{compositeII47ActualAffectionPerceptSuppliesItsOwnII45Input}}}\par
'''
    text=text.replace(anchor,anchor+'\n'+extra)
path.write_text(text)
path=here/'translation-source/II/Ethica-Part-II-JA-Proof-Trees-Working.tex'
text=path.read_text()
anchor=r'{\footnotesize\texttt{\detokenize{ThroughIIConstitution.II48}}}\par'
label='compositeII48SameFormalDeterminerDoesNotSelectOneOperation'
if label not in text:
    assert text.count(anchor)==1
    extra=r'''
\Needspace{9\baselineskip}\textbf{規定する原因があることと、作用が一つに決まること}\par
身体4を対象とする一次観念の形式的様態223には、それと異なる先行様態227がある。この先行様態は、モデルが区別する二つの作用番号のどちらについても規定する原因となる。一方、様態227の観念が表す個物6は、身体4の存在原因ではない。\par
この比較で排されるのは、指定した作用に外からの規定因がないという読みである。規定因があることだけから、二つの作用番号のうち一方だけが選ばれるとは言えない。二つの排他的な行為が同時に起こるという主張でもない。\par
{\footnotesize CompositeRecallInventory.lean}\\
{\footnotesize\texttt{\detokenize{compositeII48SameFormalDeterminerDoesNotSelectOneOperation}}}\par
'''
    text=text.replace(anchor,anchor+'\n'+extra)
path.write_text(text)
path=here/'translation-source/II/Ethica-Part-II-JA-Proof-Trees-Working.tex'
text=path.read_text()
anchor=r'{\footnotesize\texttt{\detokenize{ThroughIIConstitution.II49}}}\par'
label='compositeII49ScopedConstitutiveJudgmentDoesNotTransferThroughD2'
if label not in text:
    assert text.count(anchor)==1
    extra=r'''
\Needspace{9\baselineskip}\textbf{その観念に属する肯定を、別の観念に移さない}\par
肯定の様態を「指定された観念の形式的様態」と読む限定した再構成では、その観念について肯定を一つに定められる。実例では同じ精神の二つの観念が定義2の存在と構想の相互依存を満たすが、一方の肯定をもう一方に移すことはできない。両者の形式的様態が異なるからである。\par
一つに定まるのはここでの読みの定義による。相互依存だけから数的同一性が出ることや、知覚された像だけから肯定する態度が出ることを示したわけではない。\par
{\footnotesize CompositeRecallInventory.lean}\\
{\footnotesize\texttt{\detokenize{compositeII49ScopedConstitutiveJudgmentDoesNotTransferThroughD2}}}\par
'''
    text=text.replace(anchor,anchor+'\n'+extra)
path.write_text(text)
path=here/'translation-source/II/Ethica-Part-II-JA-Proof-Trees-Working.tex'
text=path.read_text()
old=r'\deltaaudit{能力一般と個別の作用を区別する。証明は後者の独立原因の否定。}'
new=r'\Needspace{3\baselineskip}'+old
if new not in text:
    assert text.count(old)==1
    text=text.replace(old,new)
path.write_text(text)
path=here/'translation-source/II/Ethica-Part-II-JA-Proof-Trees-Working.tex'
text=path.read_text()
anchor=r'{\footnotesize\texttt{\detokenize{ThroughIIConstitution.II49c}}}\par'
label='compositeII49cUnperceivedPrimaryModeIsOutsideScopedEquality'
if label not in text:
    assert text.count(anchor)==1
    extra=r'''
\Needspace{9\baselineskip}\textbf{個別の作用を集めたときに、どの範囲で一致するか}\par
意志を「当人が知覚している観念に結びついた判定の様態」、知性を「同じ知覚された観念の形式的様態」の集まりと定めると、両者はまったく同じ様態を含む。個別の観念ごとの対応を、その指定された範囲で集め直した結果である。\par
身体4の一次観念は、このモデルでは当の精神に属する観念として指定されていても、当人に知覚されていない。その形式的様態は上述の集まりに入らない。したがって、この限定された一致を知覚されない観念にもそのまま延ばすことはできない。\par
{\footnotesize CompositeRecallInventory.lean}\\
{\footnotesize\texttt{\detokenize{ii49cScopedModeCollectionsAgree}}}\par
{\footnotesize\texttt{\detokenize{compositeII49cUnperceivedPrimaryModeIsOutsideScopedEquality}}}\par
'''
    text=text.replace(anchor,anchor+'\n'+extra)
path.write_text(text)
path=here/'translation-source/II/Ethica-Part-II-JA-Proof-Trees-Working.tex'
text=path.read_text()
label='compositeII49ScholiumCorrectiveAccessDoesNotFixTheResponse'
if label not in text:
    import re
    anchor=re.search(r'(?m)^\\deltaaudit\{CNR 3346行[^\n]*$',text)
    assert anchor
    extra=r'''
\Needspace{9\baselineskip}\textbf{訂正の根拠を知覚することと、その場で用いること}\par
不在の外物が現前する同じ変状観念と、その不在を示す訂正観念の知覚とを、二つの場面でともに保った。当の判断に訂正観念を組み入れない場面では現前の肯定が残る。同じ訂正観念を組み入れる場面では外物の現前を否定するが、現前する像そのものは消えない。\par
この比較で違うのは、本人が訂正を知覚しているかどうかではなく、その知覚が当の判断に加わるかどうかである。判断を留保すること一般や、自由な意志の不存在をこれだけで結論するものではない。\par
{\footnotesize CompositeRecallInventory.lean}\\
{\footnotesize\texttt{\detokenize{compositeII49ScholiumCorrectiveAccessDoesNotFixTheResponse}}}\par
'''
    text=text[:anchor.end()]+'\n'+extra+text[anchor.end():]
path.write_text(text)
path=here/'translation-source/III/Ethica-Part-III-JA-Opening.tex'
text=path.read_text()
label='compositeIII01SameActionAdmitsTwoAdequateConceptualOrigins'
if label not in text:
    anchor=r'{\footnotesize\texttt{\detokenize{ThroughIIIAgency.III01}}}\par'
    assert text.count(anchor)==1
    extra=r'''
\Needspace{8\baselineskip}\textbf{異なる十全な観念が同じ能動に結びつく例}\par
精神3が知覚する二つの異なる十全な観念は、モデル上で同じ能動106に結びつく。第二部命題39・40の経路で得た観念にも、第三部命題1を適用してこの作用を得る。観念の形式的様態における帰結と、当の精神で実現する作用は別々に特定した。\par
したがって、観念ごとに能動が生じることから、観念が二つなら能動も二つだとは言えない。両観念を同じ意味で近接原因と認定するわけでもない。\par
{\footnotesize CompositeRecallInventory.lean}\\
{\footnotesize\texttt{\detokenize{compositeIII01SameActionAdmitsTwoAdequateConceptualOrigins}}}\par
'''
    text=text.replace(anchor,anchor+'\n'+extra)
path.write_text(text)
path=here/'translation-source/III/Ethica-Part-III-JA-Opening.tex'
text=path.read_text()
label='compositeIII02DirectOwnBodyIsNotCrossAttributeDetermination'
if label not in text:
    anchor=r'{\footnotesize\texttt{\detokenize{ThroughII.III02}}}\par'
    assert text.count(anchor)==1
    extra=r'''
\Needspace{8\baselineskip}\textbf{当の身体を対象とすることは、身体が観念を生むことではない}\par
第二部命題13で特定された身体4と、当の精神を第一に構成する観念をそのまま用いた。その観念はこの身体を直接に対象とするが、観念の形式的様態を表す座標は身体の座標とは別である。第三部命題2をこの組に適用して、身体から観念への思惟の決定と、観念から身体への指定の作用の決定をともに退けた。\par
この座標の区別は、備考が述べる同じ事物の二通りの表現を否定しない。排除したのは属性をまたぐ決定である。この例は一次観念が本人に知覚されることを要しない。\par
{\footnotesize CompositeRecallInventory.lean}\\
{\footnotesize\texttt{\detokenize{compositeIII02DirectOwnBodyIsNotCrossAttributeDetermination}}}\par
'''
    text=text.replace(anchor,anchor+'\n'+extra)
path.write_text(text)

path=here/'translation-source/III/Ethica-Part-III-JA-Opening.tex'
text=path.read_text()
label='iii03AgreementOnSameEffectAmongActualOrigins'
if label not in text:
    anchor=r'{\footnotesize\texttt{\detokenize{III03AtEachActualOrigin}}}\par'
    assert text.count(anchor)==1
    extra=r'''
\Needspace{10\baselineskip}\textbf{同じ作用の由来が複数あっても、十全性の判定は一致する}\par
現にいる同じ人間 $h$ が知覚する二つの観念 $i,j$ が、同じ作用 $e$ の由来であるとする。どちらの由来についても「観念が十全であること」と「その作用において当の人が能動すること」は同値になる。したがって、
\[
 H(h)\land E(h)\land P(h,i)\land O(h,i,e)\land P(h,j)\land O(h,j,e)
 \ \Longrightarrow\ (Q(i)\leftrightarrow Q(j)).
\]
共通モデルでは、命題1で確認した二つの十全な観念がともに能動106に結びつく。一方、同じ精神が現に知覚する非十全な観念は、この能動の由来ではない。異なる由来を一つに絞る必要はないが、この引数をもつ由来がそもそも存在することには別の根拠が要る。\par
{\footnotesize CompositeRecallInventory.lean}\\
{\footnotesize\texttt{\detokenize{iii03AgreementOnSameEffectAmongActualOrigins}}}\\
{\footnotesize\texttt{\detokenize{compositeIII03TwoAdequateOriginsButNoFragmentaryOriginForSameAct}}}\par
'''
    text=text.replace(anchor,anchor+'\n'+extra)
path.write_text(text)

path=here/'translation-source/III/Ethica-Part-III-JA-Opening.tex'
text=path.read_text()
text=re.sub(r'(?m)^ (?:H\(h\)\\land E\(h\)\\land )*P\(h,i\)(?=\\land O\(h,i,e\)\\land P\(h,j\))',
    lambda _: r' H(h)\land E(h)\land P(h,i)',text)
label='compositeIII04ExternalDestructionIsWithinOneAttribute'
if label not in text:
    anchor=r'{\footnotesize\texttt{\detokenize{ThroughIIIPersistence.III04}}}\par'
    assert text.count(anchor)==1
    extra=r'''
\Needspace{8\baselineskip}\textbf{外的な原因でも、同じ属性に属しうる}\par
共通モデルでは、外物120が後の時点に失われ、その破壊には124が働く。両者は同じ延長の属性に属する。命題4がこの破壊因を外的とするのは、それが破壊される当の事物の本性の内にとどまらないためであり、別の属性に属するからではない。第三部命題2で排した属性間の決定を持ち込む必要はない。\par
{\footnotesize CompositeRecallInventory.lean}\\
{\footnotesize\texttt{\detokenize{compositeIII04ExternalDestructionIsWithinOneAttribute}}}\par
'''
    text=text.replace(anchor,anchor+'\n'+extra)
path.write_text(text)

path=here/'translation-source/IV/Ethica-Part-IV-JA-Reading.tex'
text=path.read_text()
label='compositeIV31D1DoesNotExcludeUncertifiedPreservation'
if label not in text:
    anchor=r'{\footnotesize\texttt{\detokenize{OperativeCommonAttribute.lean / IV31GoodFromWitnessedTransfer}}}\par'
    assert text.count(anchor)==1
    extra=r'''
\Needspace{9\baselineskip}\textbf{「本部定義1」と読み替えても、保存と善は一致しない}\par
Carracedo Fragaの\href{https://www.fbbva.es/wp-content/uploads/2024/09/23_Spinoza_Etica.pdf\#page=284}{ガリシア語版（284頁、注26）}は、ここを「本部定義1」と校訂する。これは写本の異読ではなく、刊本の引用を修正する提案である。\par
定義1の善には、その人に実際に有用であることに加えて、有用だと確かに知ることも要る。身体4が存続し、保存の努力があり、人3に有用であることを保ったまま、当人がそれを確かに知る条件だけを取り除くと、この事例は善でも悪でもなくなる。ゆえに「有用」と「有用だと確かに知る」を区別するかぎり、定義1だけから中立なものが保存に役立たないとは言えない。これは当該定義の範囲での検査であり、引用公理の同定とは別である。\par
{\footnotesize CompositeRecallInventory.lean}\\
{\footnotesize\texttt{\detokenize{compositeIV31D1DoesNotExcludeUncertifiedPreservation}}}\par
'''
    text=text.replace(anchor,anchor+'\n'+extra)
path.write_text(text)

path=here/'translation-source/III/Ethica-Part-III-JA-Opening.tex'
text=path.read_text()
label='compositeIII05TwoPartsAndDestructionDoNotDestroyWhole'
if label not in text:
    anchor=r'{\footnotesize\texttt{\detokenize{ThroughIIIPersistence.III05}}}\par'
    assert text.count(anchor)==1
    extra=r'''
\Needspace{8\baselineskip}\textbf{同じ身体の部分を壊せることと、身体そのものを壊せること}\par
「同じ主体にある」を身体論で実際に使った部分関係で読むと、112と116はともに身体4の部分である。116は112を破壊しうるが、命題4を身体4と内的な部分116に適用すると、116が身体4そのものを破壊することは排除される。\par
したがってこの読みでは、部分間の破壊を主体の内側からの破壊へ移す補完を、他の条件と同時に置くことはできない。これは、部分間の破壊によって必ず身体の同一性が失われる、という強い読みとは区別される。\par
{\footnotesize CompositeRecallInventory.lean}\\
{\footnotesize\texttt{\detokenize{compositeIII05TwoPartsAndDestructionDoNotDestroyWhole}}}\par
'''
    text=text.replace(anchor,anchor+'\n'+extra)
path.write_text(text)

path=here/'translation-source/III/Ethica-Part-III-JA-Opening.tex'
text=path.read_text()
label='compositeIII06OppositionDoesNotPreventActualLaterAbsence'
if label not in text:
    anchor=r'{\footnotesize\texttt{\detokenize{ThroughIIIPersistence.III06}}}\par'
    assert text.count(anchor)==1
    extra=r'''
\Needspace{8\baselineskip}\textbf{抵抗と存続の成否は別である}\par
前の時点に存在する外物120について、命題6を適用して自己保存の努力を得た。120を破壊する原因124は120の本性にとって外的であり、両者は命題5でいう相反するものになる。その条件のもとで120は124に抵抗する。それでも124による破壊があり、120は後の時点には存在しない。\par
同じ事物と同じ原因について、保存しようとする働きと、実際に保存できなかったことが両立する。証明で使う抵抗は、外的原因より強いことを意味しない。\par
{\footnotesize CompositeRecallInventory.lean}\\
{\footnotesize\texttt{\detokenize{compositeIII06OppositionDoesNotPreventActualLaterAbsence}}}\par
'''
    text=text.replace(anchor,anchor+'\n'+extra)
path.write_text(text)

path=here/'translation-source/III/Ethica-Part-III-JA-Opening.tex'
text=path.read_text()
label='compositeIII08SameUnlimitedEndRuleDifferentActualSurvival'
if label not in text:
    anchor=r'{\footnotesize\texttt{\detokenize{ThroughIIIPersistence.III08}}}\par'
    assert text.count(anchor)==1
    extra=r'''
\Needspace{8\baselineskip}\textbf{内在的な終期がなくても、二つの事物の存続は異なる}\par
同じ二時点について、身体4と外物120のいずれにも本性だけで決まる終期はない。身体4にはこの比較の終点までに働く破壊因がなく、先行時点に存在する身体4へ命題8を適用すると後の存在が出る。外物120は先行時点に存在するが、124による外からの破壊があるので、その持続条件を満たさない。実際、この外物は後の時点には存在しない。\par
{\footnotesize CompositeRecallInventory.lean}\\
{\footnotesize\texttt{\detokenize{compositeIII08SameUnlimitedEndRuleDifferentActualSurvival}}}\par
'''
    text=text.replace(anchor,anchor+'\n'+extra)
path.write_text(text)

path=here/'translation-source/III/Ethica-Part-III-JA-Opening.tex'
text=path.read_text()
label='compositeIII07PairedMindBodyDoNotShareEffectProfile'
if label not in text:
    anchor=r'{\footnotesize\texttt{\detokenize{ThroughIIIPersistence.III07}}}\par'
    assert text.count(anchor)==1
    extra=r'''
\Needspace{12\baselineskip}\textbf{働きの一致は同じ事物の二つの捉え方について成り立つ}\par
第二部命題13が与える同じ精神とその身体について、命題7をそれぞれに適用した。各々で、現実的な本質から従う効果と自己保存の努力の効果が一致する。精神3の作用106はその精神の効果に入る。身体4では身体側の効果108があり、作用106は身体4自身の効果には入らない。\par
したがって、一致を示したのはそれぞれの事物の内部での二つの効果の範囲であって、精神とその身体の効果の集合を同一視したのではない。身体と観念の対応は保たれている。\par
{\footnotesize CompositeRecallInventory.lean}\\
{\footnotesize\texttt{\detokenize{compositeIII07PairedMindBodyDoNotShareEffectProfile}}}\par
'''
    text=text.replace(anchor,anchor+'\n'+extra)
path.write_text(text)

path=here/'translation-source/III/Ethica-Part-III-JA-Opening.tex'
text=path.read_text()
label='compositeIII09EffortAwarenessDoesNotFixExternalOrigin'
if label not in text:
    anchor=r'{\footnotesize\texttt{\detokenize{ThroughIIIEmbodied.III09}}}\par'
    assert text.count(anchor)==1
    extra=r'''
\Needspace{8\baselineskip}\textbf{努力を意識しても、身体や外因を完全に知るとは限らない}\par
共通モデルで命題9により得た精神3の努力の自覚と、その精神が知覚する非十全な変状観念を同時に取る。この精神は、自分の身体4を直接に知るわけではなく、身体4を対象とする一次観念もその場で知覚していない。\par
第二部命題16の系2の検査では、その同じ変状観念に身体4が対応する一方で、対応しうる外物は108と120の二つある。努力の自覚は身体変状を介したものであり、同じ観念から外因まで一つに定まることを意味しない。\par
{\footnotesize CompositeRecallInventory.lean}\\
{\footnotesize\texttt{\detokenize{compositeIII09EffortAwarenessDoesNotFixExternalOrigin}}}\par
'''
    text=text.replace(anchor,anchor+'\n'+extra)
path.write_text(text)

path=here/'translation-source/III/Ethica-Part-III-JA-Opening.tex'
text=path.read_text()
label='compositeIII10ActualDestroyerCanBePerceivedWithoutCooccurrence'
if label not in text:
    anchor=r'{\footnotesize\texttt{\detokenize{ThroughIIIEmbodied.III10}}}\par'
    assert text.count(anchor)==1
    extra=r'''
\Needspace{12\baselineskip}\textbf{実際に身体を破壊する外物でも、表象することはできる}\par
二人目の身体112を破壊する外物116を取る。第三部命題4・5を適用すると、116は112の内にとどまらず、両者は破壊の点で同じ担い手に共存しない。他方、116を対象とする観念を、この人の知覚と「この精神を構成するかぎりで神が持つ観念」の両方に同じように加えても、第二部の原文層の条件は保たれる。\par
外物の表象と、その外物が身体の内部に存在することは別である。これは破壊する外物を表す範囲での検査であって、当の身体の存在と両立しない観念まで一律に精神に認めるものではない。\par
{\footnotesize CompositeRecallInventory.lean}\\
{\footnotesize\texttt{\detokenize{compositeIII10ActualDestroyerCanBePerceivedWithoutCooccurrence}}}\par
'''
    text=text.replace(anchor,anchor+'\n'+extra)
path.write_text(text)

path=here/'translation-source/III/Ethica-Part-III-JA-Opening.tex'
text=path.read_text()
label='compositeIII11SameActualOperationPermitsOppositePowerDirection'
if label not in text:
    anchor=r'{\footnotesize\texttt{\detokenize{ThroughIIIEmbodied.III11}}}\par'
    assert text.count(anchor)==1
    extra=r'''
\Needspace{12\baselineskip}\textbf{同じ作用と観念を保っても、力の増減までは決まらない}\par
外物120が身体4の作用を生み、精神3がその作用を表す観念を知覚するという事例を保つ。身体の能力は上がり、精神の実際の能動106も失われない。それでも、この二時点における精神の能力の配分だけを変えると、精神の能力が下がる比較が可能である。\par
これは同じ因果と表象のもとでの比較であり、身体と精神の能力が実際に逆向きに変わると主張するものではない。命題11の向きの一致には、因果・表象との対応に加えて能力の増減方向を結ぶ条件が要る。\par
{\footnotesize CompositeRecallInventory.lean}\\
{\footnotesize\texttt{\detokenize{compositeIII11SameActualOperationPermitsOppositePowerDirection}}}\par
'''
    text=text.replace(anchor,anchor+'\n'+extra)
path.write_text(text)

path=here/'translation-source/III/Ethica-Part-III-JA-Opening.tex'
text=path.read_text()
label='compositeIII12III13BlockingAndSeekingAreSeparate'
if label not in text:
    anchor=r'{\footnotesize\texttt{\detokenize{ThroughIIIEmbodied.III13}}}\par'
    assert text.count(anchor)==1
    extra=r'''
\Needspace{11\baselineskip}\textbf{像が消えることと、別の像を求めたことは別である}\par
命題12の例では、外物120が現に不在でも、その像が現前しているかぎり、精神はそれを想像する方へ向かう。第二部命題17の排除条件をこの像にかける比較では、120の像は消えるが、同じ観念で表される別の外物108の像は残る。\par
像が残ったという事実から、精神が120を避けるために108を求めたとは言えない。このモデルで求める像に指定された対象は108ではない。現前の排除、別の像の現前、それを求める努力は別の条件である。\par
{\footnotesize CompositeRecallInventory.lean}\\
{\footnotesize\texttt{\detokenize{compositeIII12III13BlockingAndSeekingAreSeparate}}}\par
'''
    text=text.replace(anchor,anchor+'\n'+extra)
label='compositeIII14LearnedPairDoesNotMakeAffectRecallSymmetric'
if label not in text:
    anchor=r'{\footnotesize\texttt{\detokenize{ThroughIIIEmbodied.III14}}}\par'
    assert text.count(anchor)==1
    extra=r'''
\Needspace{11\baselineskip}\textbf{同時に経験した二つの感情が、両方向で再発するとは限らない}\par
中立の感情50と喜び51を初回に同時に経験し、後にも喜び51を経験する場合を保った。第二部命題18の検査と同じく、後の時点に外物108は想起されるが、外物120は逆向きには想起されない。ここでは後の中立の感情50も生じないように区別できる。\par
初回の二つの感情と後の喜びを保っても、同じ記憶の連合が両方向に働くという条件、あるいは残る側の感情が他方を再発させる条件は、それだけでは得られない。\par
{\footnotesize CompositeRecallInventory.lean}\\
{\footnotesize\texttt{\detokenize{compositeIII14LearnedPairDoesNotMakeAffectRecallSymmetric}}}\par
'''
    text=text.replace(anchor,anchor+'\n'+extra)
path.write_text(text)

path=here/'translation-source/III/Ethica-Part-III-JA-Opening.tex'
text=path.read_text()
label='compositeIII15AccidentalJoyDoesNotSupplyDesireForItsCue'
if label not in text:
    anchor=r'{\footnotesize\texttt{\detokenize{ThroughIIIEmbodied.III15}}}\par'
    assert text.count(anchor)==1
    extra=r'''
\Needspace{11\baselineskip}\textbf{喜びのきっかけと、欲望の対象を区別する}\par
共通モデルでは、外物108を喜び51の連合上のきっかけとできる。別の外物120には欲求とその自覚があり、命題9の備考でいう欲望が成り立つ。一方、喜びのきっかけになった108を欲するとは限らない。\par
これは、原文が類推で述べる欲望の付帯的な原因を否定するものではない。喜びが連合により生じる証明だけでは、その事物をめぐる欲求と自覚は出ないという区別である。\par
{\footnotesize CompositeRecallInventory.lean}\\
{\footnotesize\texttt{\detokenize{compositeIII15AccidentalJoyDoesNotSupplyDesireForItsCue}}}\par
'''
    text=text.replace(anchor,anchor+'\n'+extra)
label='compositeIII15To17OneObjectHasTwoCauseRoles'
if label not in text:
    anchor=r'{\footnotesize\texttt{\detokenize{ThroughIIIEmbodied.III17}}}\par'
    assert text.count(anchor)==1
    extra=r'''
\Needspace{11\baselineskip}\textbf{同じ外物が、どの感情に対して何をするか}\par
外物108は喜び51の付帯的なきっかけではあるが、その喜びの作用因ではない。一方、外物108は悲しみ52の作用因だが、その悲しみはここでいう付帯的な連合として生じてはいない。この二つを混同せず、同じ外物への二つの向きを表せる。\par
作用因か付帯的なきっかけかは、その外物だけでなく、問題となる感情によって決まる。同じ対象を愛し憎むことから、同じ一つの感情が喜びでも悲しみでもあるとは言えない。二つの向きをそのまま保っても、当の喜びと悲しみの強さの一致は別の条件である。\par
{\footnotesize CompositeRecallInventory.lean}\\
{\footnotesize\texttt{\detokenize{compositeIII15To17OneObjectHasTwoCauseRoles}}}\\
{\footnotesize\texttt{\detokenize{compositeIII17SameOrientationsDoNotForceEqualMagnitude}}}\par
'''
    text=text.replace(anchor,anchor+'\n'+extra)
path.write_text(text)

path=here/'translation-source/III/Ethica-Part-III-JA-Opening.tex'
text=path.read_text()
label='compositeIII18SameFutureImageJoyWithHopeOrSecurity'
if label not in text:
    anchor=r'（CNR 4074–4083行）\par'
    assert text.count(anchor)==1
    extra=r'''
\Needspace{12\baselineskip}\textbf{同じ未来像に、疑いがある場合とない場合}\par
未来に置かれた外物120の同じ像、同じ作用、そして既に確認した喜びを保ち、成り行きへの疑いの有無だけを変えた。疑いがある方は備考でいう希望、ない方は安心に対応する。この比較では、喜びの大きさの変動までは扱わない。\par
また、外物108への喜びと悲しみの二つの向きを保ち、同じ疑いのある未来の見方に置くと、希望に対応する向きと恐れに対応する向きがともにある。これは感情全体が一度に増え、かつ減るという意味ではない。\par
{\footnotesize CompositeRecallInventory.lean}\\
{\footnotesize\texttt{\detokenize{compositeIII18SameFutureImageJoyWithHopeOrSecurity}}}\\
{\footnotesize\texttt{\detokenize{compositeIII18OneUnresolvedViewMaySupportHopeAndFear}}}\par
'''
    text=text.replace(anchor,anchor+'\n'+extra)
path.write_text(text)

path=here/'translation-source/III/Ethica-Part-III-JA-Opening.tex'
text=path.read_text()
updates=[
('III20','compositeIII20DestructionRouteDoesNotFixReversePreservation',r'''破壊の像を見て喜ぶ命題20の経路と、命題19の保存の経路を保ったまま、遠ざけたい対象108の保存の像を喜び51に結びつけられる。命題20の結論を裏返しても、保存の像から悲しみは出ない。命題23には、その保存の像が排除しようとする当の努力を妨げるという別の前提が要る。変更後のモデルはこの前提を満たさない。''','compositeIII23PreservationOppositionIsAnExtraBridge'),
('III22','compositeIII22III24AttributionWithoutActualOtherAffect',r'''精神3は相手108の喜びを思い描き、自分の喜びを外物120に帰属させる。この時点では108も120も現に存在せず、108自身の喜びは記録されない。120は当人の喜びの作用因でもない。像の内容、当人の感情、原因の帰属は別である。''',None),
('III26Presented','compositeIII25III26BothEffortsWithoutActualContent',r'''精神3には、外物108について対象120の像を肯定する努力と否定する努力の両方がある。二つの方向を支える感情反応は異なる。同じ時点で120を現前するものとして想像していても、120は現に存在しない。二つの努力は、一つの命題に正反対の真理値を与えることではない。''',None),
('III27c1','compositeIII27CorollaryChangesPriorNeutralityAtNextStage',r'''初めの記録段階まで外物120を愛しも憎みもしなかったという条件が成り立つ。その段階で当人の喜びが120に帰属する。したがって次の段階では、120への過去の中立性を再び仮定できない。これは120が実際に喜びを引き起こしたという主張ではない。''',None)]
for n,label,body,extra in updates:
    if label not in text:
        anchor=r'{\footnotesize\texttt{\detokenize{ThroughIIIEmbodied.'+n+r'}}}\par'
        assert text.count(anchor)==1,n
        ref=lambda l:r'{\footnotesize\texttt{\detokenize{'+l+r'}}}\par'
        note=r'\Needspace{10\baselineskip}\textbf{共通モデルの照合}\par'+'\n'+body+r'\par'+'\n'+r'{\footnotesize CompositeRecallInventory.lean}\\'+'\n'+ref(label)
        if extra: note+='\n'+ref(extra)
        text=text.replace(anchor,anchor+'\n'+note,1)
path.write_text(text)

path=here/'translation-source/III/Ethica-Part-III-JA-Opening.tex'
text=path.read_text()
updates=[
('III28Promote / III28Remove','compositeIII28EffortSurvivesWhenPracticalAvailabilityDoesNot',r'''外物120に向かう喜びと、その像を保とうとする努力は、同じ結果を実践上の目標にできるという条件がなくても残る。産出を目指すという命題28の結論にはこの条件が要る。結果が現実に絶対に不可能だという意味ではない。'''),
('III29','compositeIII29III30ReviewedProjectIsNotThePerformedDeed',r'''精神3が他者の反応を見越して目指す行為105と、当人が実際に行った行為106を区別した。105を目指す経路は106を目指す経路ではない。逆に、106を実際に行ったことから、105も実行したとは言えない。'''),
('III30','compositeIII30SelfAttributionDoesNotSupplyEfficientSource',r'''当人が実際に行った行為106について、自分を原因だと見なし、他者の像に応じて喜び51を感じる経路を保てる。それでも行為106が喜び51の作用因であるとは限らない。行為の実行、原因の自己帰属、模倣した喜びの作用因は別である。''')]
for n,label,body in updates:
    if label not in text:
        anchor=r'{\footnotesize\texttt{\detokenize{ThroughIIIEmbodied.'+n+r'}}}\par'
        assert text.count(anchor)==1,n
        note=r'\Needspace{10\baselineskip}\textbf{共通モデルの照合}\par'+'\n'+body+r'\par'+'\n'+r'{\footnotesize CompositeRecallInventory.lean}\\'+'\n'+r'{\footnotesize\texttt{\detokenize{'+label+r'}}}\par'
        text=text.replace(anchor,anchor+'\n'+note,1)
path.write_text(text)

path=here/'translation-source/III/Ethica-Part-III-JA-Opening.tex'
text=path.read_text()
updates=[
('III31 / III31Conflict','compositeIII31AddedAttributionCanUseOneJoy',r'''先の支持と模倣による支持がどちらも記録されていても、当人に生じた喜びは一つのままであり得る。この例では、同じ喜びが外物108と120の両方に帰属するが、120はその作用因ではない。支持が二つあることから、感情がもう一つ生じたとも、喜びが強まったとも言えない。'''),
('III32','compositeIII32RemovalNeedsTheOutcomeLink',r'''他者が先に対象120を排他的に利用する予約と、自分が後で同じ結果を産出しようとする目標を固定した。後で目指す結果が当の障害108を除く手段だという関係があるときに限って、この比較では障害を除く目標が成立する。予約の排他性から、その手段や除去の目標は出ない。''')]
for n,label,body in updates:
    if label not in text:
        anchor=r'{\footnotesize\texttt{\detokenize{ThroughIIIEmbodied.'+n+r'}}}\par'
        assert text.count(anchor)==1,n
        note=r'\Needspace{10\baselineskip}\textbf{共通モデルの照合}\par'+'\n'+body+r'\par'+'\n'+r'{\footnotesize CompositeRecallInventory.lean}\\'+'\n'+r'{\footnotesize\texttt{\detokenize{'+label+r'}}}\par'
        text=text.replace(anchor,anchor+'\n'+note,1)
path.write_text(text)

path=here/'translation-source/III/Ethica-Part-III-JA-Opening.tex'
text=path.read_text()
items=[
('III34','compositeIII34TwoOrderedAidsStillNeedStrictJoyTransfer',r'''相手からの愛の像と、それが努力を助ける強さに、それぞれ二段階の順序を置いても、当人に記録された喜びが一つしかなければ、喜びの厳密な増大を比較できない。像と助けの大小はここで仮定した順序であり、実際に返された愛の測定ではない。命題34には、助けの違いに対応する喜びの比較を可能にする前提が要る。'''),
('III35','compositeIII35RivalBondBridgeCannotBeAddedUnchanged',r'''愛する対象108と競合相手120の像がともにある場合でも、120に悲しみを帰属できるとは限らない。この像と帰属の関係を固定すると、先行する排他的な結び付きと、他者の同等以上の結び付きの像を登録しても、命題35で競合相手に悲しみを結び付ける補完を満たせない。二つの像を持つことと、二つの対象に憎しみが向くことは別である。''')]
for n,label,body in items:
    if label not in text:
        anchor=r'{\footnotesize\texttt{\detokenize{ThroughIIIEmbodied.'+n+r'}}}\par'
        assert text.count(anchor)==1,n
        note=r'\Needspace{10\baselineskip}\textbf{共通モデルの照合}\par'+'\n'+body+r'\par'+'\n'+r'{\footnotesize CompositeRecallInventory.lean}\\'+'\n'+r'{\footnotesize\texttt{\detokenize{'+label+r'}}}\par'
        text=text.replace(anchor,anchor+'\n'+note,1)
path.write_text(text)

path=here/'translation-source/III/Ethica-Part-III-JA-Opening.tex'
text=path.read_text()
items=[
('III36c','compositeIII36cRememberedJoyAndGriefWithExplicitLoss',r'''連想で呼び戻された喜びと、外物120への帰属を保つ。それだけではその像の喪失は与えられない。愛するものとしての喪失を別に登録した場合、命題36で得た喜びの帰属を命題19の経路につなぎ、同じ対象について悲しみ52を得る。喜びの作用因が120であることや、120が現実に失われたことは結論ではない。'''),
('III37','compositeIII37NonStrictFirstLinkCannotBeCuredByStrictEffort',r'''悲しみの原因と感情を固定して、二つの順序リンクを切り分ける。最初の比較で二つの入力が同じ値に移るなら、後段が厳密に順序を保っても増大は出ない。ここでの数は二つの順序を区別する検査値であり、感情の計測値ではない。''')]
for n,label,body in items:
    if label not in text:
        anchor=r'{\footnotesize\texttt{\detokenize{ThroughIIIEmbodied.'+n+r'}}}\par'
        assert text.count(anchor)==1,n
        note=r'\Needspace{11\baselineskip}\textbf{共通モデルの照合}\par'+'\n'+body+r'\par'+'\n'
        if n=='III36c':
            note+=r'{\footnotesize AffectiveComparisons.lean \,/\, \texttt{\detokenize{ThroughIIIEmbodied.III36cPresented}}}\par'+'\n'
        note+=r'{\footnotesize CompositeRecallInventory.lean}\\'+'\n'+r'{\footnotesize\texttt{\detokenize{'+label+r'}}}\par'
        text=text.replace(anchor,anchor+'\n'+note,1)
path.write_text(text)

path=here/'translation-source/III/Ethica-Part-III-JA-Opening.tex'
text=path.read_text()
items=[
('III38 / III38AboveBaseline','compositeIII38SameCauseHasExactMaximumThreshold',r'''同じ外因の寄与を (z)、先行する努力が妨げられたことによる悲しみを (a<b) と置く。合成を最大値で読むと、(max(z,a)<max(z,b)) が成り立つのは (z<b) の場合、かつその場合に限る。原因が同じでも、増えた成分が共通の寄与を超えなければ全体は強まらない。これは最大値を採用した場合の判定で、原文がこの合成則を指定したという意味ではない。'''),
('III40','compositeIII40ThirdSourceRemainsAfterSelfCreditIsExcluded',r'''外物120の像は現前し、自分の行為106をこの悲しみの原因とは見なしていない。それでも、この悲しみ52の作用因として登録されているのは108である。この検査では、悲しみ52の外的帰属先としても108しか残らない。自己原因を否定しても、像に現れる当の相手だけが残るわけではない。''')]
for n,label,body in items:
    if label not in text:
        anchor=r'{\footnotesize\texttt{\detokenize{ThroughIIIEmbodied.'+n+r'}}}\par'
        assert text.count(anchor)==1,n
        note=r'\Needspace{11\baselineskip}\textbf{共通モデルの照合}\par'+'\n'+body+r'\par'+'\n'
        note+=r'{\footnotesize CompositeRecallInventory.lean}\\'+'\n'+r'{\footnotesize\texttt{\detokenize{'+label+r'}}}\par'
        text=text.replace(anchor,anchor+'\n'+note,1)
path.write_text(text)

path=here/'translation-source/III/Ethica-Part-III-JA-Opening.tex'
text=path.read_text()
items=[
('III42','compositeIII42DisappointmentDoesNotAttributeGriefToRecipient',r'''贈与106、受け手120、期待した返礼の像108、失望による悲しみ52を区別した。贈与と期待と「返礼がない」という判断を保ち、命題42の経路で悲しみを得ても、この共通事例では悲しみが帰属する先は期待した内容108であって、受け手120ではない。相手が実際に感謝したかどうかはこの推論の結論ではない。'''),
('III43AddedHatred / III43Suppressed','compositeIII43CountereffortEndsInfluenceOnlyInRegisteredConflict',r'''対抗する努力の順序を固定しても、それが先行する影響と同じ競合に属していなければ、先行する影響が終わるとは言えない。同じ競合として登録した方では、命題43の順序経路がその影響の終わりを導く。これは、その時に悲しみ52が経験されたという記録を取り消すことではない。''')]
for n,label,body in items:
    if label not in text:
        anchor=r'{\footnotesize\texttt{\detokenize{ThroughIIIEmbodied.'+n+r'}}}\par'
        assert text.count(anchor)==1,n
        note=r'\Needspace{11\baselineskip}\textbf{共通モデルの照合}\par'+'\n'+body+r'\par'+'\n'
        note+=r'{\footnotesize CompositeRecallInventory.lean}\\'+'\n'+r'{\footnotesize\texttt{\detokenize{'+label+r'}}}\par'
        text=text.replace(anchor,anchor+'\n'+note,1)
path.write_text(text)

label='compositeIII44IIIIV46ReplacedStanceRequiresCessation'
cases=[
('III','Ethica-Part-III-JA-Opening.tex','ThroughIIIEmbodied.III44 / III44SameObject',
r'''同じ対象108への実際の悲しみを先の時点に、喜びを後の時点に置いたうえで、後にも悲しみが残る場合と残らない場合を比べた。どちらも「先に憎み、後で喜んだ」と言えるが、後の悲しみがない方だけが憎しみから愛への転換となる。記憶の手がかりと作用因の規則は保った。この比較は転換の条件を確かめるもので、喜びの大きさが増すことまでは示さない。'''),
('IV','Ethica-Part-IV-JA-Reading.tex','GenerousReply.lean / IV46LaterJoyAfterCessation',
r'''第三部命題44の同じ対象・二時点の条件を、第四部命題46の情動の変化に接続した。先の悲しみと後の喜びを同じにして、後の悲しみだけを変えると、それが止んだ事例だけで第四部の変化が成り立つ。好意を示した行為が停止を引き起こした、という因果はこの比較に含まれない。''')]
for sec,filename,n,body in cases:
    path=here/'translation-source'/sec/filename
    text=path.read_text()
    if label not in text:
        anchor=r'{\footnotesize\texttt{\detokenize{'+n+r'}}}\par'
        assert text.count(anchor)==1,n
        note=r'\Needspace{11\baselineskip}\textbf{共通モデルの照合}\par'+'\n'+body+r'\par'+'\n'
        note+=r'{\footnotesize CompositeRecallInventory.lean}\\'+'\n'+r'{\footnotesize\texttt{\detokenize{'+label+r'}}}\par'
        path.write_text(text.replace(anchor,anchor+'\n'+note,1))

label='compositeIII45DepictedRivalTransfersSadnessWithoutEfficientCause'
path=here/'translation-source/III/Ethica-Part-III-JA-Opening.tex'
text=path.read_text()
if label not in text:
    anchor=r'{\footnotesize\texttt{\detokenize{ThroughIIIEmbodied.III45}}}\par'
    assert text.count(anchor)==1
    note=r'''
\Needspace{11\baselineskip}\textbf{共通モデルの照合}\par
同じ相手108の悲しみの像と、自分に生じた悲しみ52を保ったまま、その像のうちで外物120を原因と見なすかだけを変えた。120を同じ像の原因として登録した方では、命題22を直接使って120への憎しみを導ける。登録しない方ではその帰属は成立しない。どちらの場合も、120が実際の作用因になるわけではない。\par
{\footnotesize TransferredAffects.lean \,/\, \texttt{\detokenize{ThroughIIIEmbodied.III45Presented}}}\par
{\footnotesize CompositeRecallInventory.lean}\\
{\footnotesize\texttt{\detokenize{compositeIII45DepictedRivalTransfersSadnessWithoutEfficientCause}}}\par
'''
    path.write_text(text.replace(anchor,anchor+'\n'+note,1))
path=here/'translation-source/IV/Ethica-Part-IV-JA-Reading.tex'
text=path.read_text()
old='共通モデルで対象108への喜びと悲しみが記録されるのは同じ時点である。'
new='基本の共通事例では、対象108への喜びと悲しみは同じ時点に記録されている。'
if old in text:
    assert text.count(old)==1
    path.write_text(text.replace(old,new,1))

path=here/'translation-source/III/Ethica-Part-III-JA-Opening.tex'
text=path.read_text()
label='compositeIII46MembershipWithoutAnImageDoesNotExtendOrientation'
if label not in text:
    anchor=r'{\footnotesize\texttt{\detokenize{ThroughIIIEmbodied.III46}}}\par'
    assert text.count(anchor)==1
    note=r'''
\Needspace{11\baselineskip}\textbf{共通モデルの照合}\par
同じ集団ラベル53に、先に確認していた外物108のほか、第三の対象116を登録した。対象108は実際に想像されているので命題46の経路で喜びを帰属できる。しかし116を想像する出来事はこのモデルにない。ラベルを共有することだけでは116への喜びは生じない。集団への帰属と、その成員が現に想像される条件は別であり、どちらも作用因を置き換えない。\par
{\footnotesize CompositeRecallInventory.lean}\\
{\footnotesize\texttt{\detokenize{compositeIII46MembershipWithoutAnImageDoesNotExtendOrientation}}}\par
'''
    path.write_text(text.replace(anchor,anchor+'\n'+note,1))

label='compositeIII47EarlierNeutralityGivesDistinctImitatedGrief'
path=here/'translation-source/III/Ethica-Part-III-JA-Opening.tex'
text=path.read_text()
if label not in text:
    anchor=r'{\footnotesize\texttt{\detokenize{ThroughIIIEmbodied.III47}}}\par'
    assert text.count(anchor)==1
    note=r'''
\Needspace{11\baselineskip}\textbf{共通モデルの照合}\par
以前に喜びや悲しみを感じなかったという条件ではない。想像する当の対象120に、先に愛も憎しみも向いていなかったことを確かめる。そのうえで、後の段階に喜び51を保ったまま、命題27の模倣を同じ身体作用に適用して悲しみ52を得る。二つの方向は同じ一つの感情ではない。対象120が現に悲しんだことや、喜びがこの模倣から発生したことは結論に含まれない。\par
{\footnotesize TransferredAffects.lean \,/\, \texttt{\detokenize{ThroughIIIEmbodied.III47AtEarlierNeutrality}}}\par
{\footnotesize CompositeRecallInventory.lean}\\
{\footnotesize\texttt{\detokenize{compositeIII47EarlierNeutralityGivesDistinctImitatedGrief}}}\par
'''
    path.write_text(text.replace(anchor,anchor+'\n'+note,1))

path=here/'translation-source/III/Ethica-Part-III-JA-Opening.tex'
text=path.read_text()
items=[
('III48 / III48AllRoutes / III48Partial','compositeIII48DetachmentKeepsSadnessAndOtherAttribution',r'''同じ悲しみ52から対象120への帰属だけを外した。命題48によって120に向かう経路は成り立たなくなるが、悲しみ52そのものと108への帰属は残る。一つの原因への帰属を外すことと、感情を消したりすべての原因との結び付きを外したりすることは異なる。'''),
('III50','compositeIII50DatedDoubtIsNotInstability',r'''命題36でも用いた同じ連想記録を使い、同じ喜び51を後の段階で取り出した。未来の像と成り行きへの疑いを固定し、当の喜びが不安定であるという条件だけを変えた。条件を保つ方では希望の判定が成立するが、外した方では、未来の像を疑いながら喜んでいても、その判定は成立しない。この比較は感情の変動を実測したものではない。''')]
for n,label,body in items:
    if label not in text:
        anchor=r'{\footnotesize\texttt{\detokenize{ThroughIIIEmbodied.'+n+r'}}}\par'
        assert text.count(anchor)==1,n
        note=r'\Needspace{11\baselineskip}\textbf{共通モデルの照合}\par'+'\n'+body+r'\par'+'\n'
        if n=='III50': note+=r'{\footnotesize AttributionAndVariation.lean \,/\, \texttt{\detokenize{ThroughIIIEmbodied.III50FromRecurrence}}}\par'+'\n'
        note+=r'{\footnotesize CompositeRecallInventory.lean}\\'+'\n'+r'{\footnotesize\texttt{\detokenize{'+label+r'}}}\par'
        text=text.replace(anchor,anchor+'\n'+note,1)
path.write_text(text)

path=here/'translation-source/III/Ethica-Part-III-JA-Opening.tex'
text=path.read_text()
label='compositeIII52SwitchRecordStillNeedsShorteningRule'
if label not in text:
    anchor=r'{\footnotesize\texttt{\detokenize{ThroughIIIEmbodied.III52}}}\par'
    assert text.count(anchor)==1
    note=r'''
\Needspace{11\baselineskip}\textbf{共通モデルの照合}\par
外物120の像から外物108を想起することを、第二部命題18に基づいて示す。この想起を注意が移ったという記録としても、どちらを長く眺めるかはそれだけでは決まらない。時間の比較を与える補完を明記した場合は命題52の経路が通る。同じ二つの記録に等しい注意時間を割り当てると、時間が短くなるという補完は成り立たない。\par
{\footnotesize CompositeRecallInventory.lean}\\
{\footnotesize\texttt{\detokenize{compositeIII52SwitchRecordStillNeedsShorteningRule}}}\par
'''
    path.write_text(text.replace(anchor,anchor+'\n'+note,1))

path=here/'translation-source/III/Ethica-Part-III-JA-Opening.tex'
text=path.read_text()
label='compositeIII55ImageNotEnoughForSpecificBlockedEffort'
if label not in text:
    anchor=r'{\footnotesize\texttt{\detokenize{ThroughIIIEmbodied.III55}}}\par'
    assert text.count(anchor)==1
    note=r'''
\Needspace{11\baselineskip}\textbf{共通モデルの照合}\par
自己を認識する同じ人に、実際の働き106、無力の像52、悲しみ52を認めても、その働きが像によって妨げられたとは言えない。当の努力が妨げられたという記録を置いた場合に、命題54を経由する命題55の経路が通る。この比較は、無力の像から特定の努力の妨げに進む第一の補完を検査するものであり、悲しみが生じないという反例ではない。\par
{\footnotesize CompositeRecallInventory.lean}\\
{\footnotesize\texttt{\detokenize{compositeIII55ImageNotEnoughForSpecificBlockedEffort}}}\par
'''
    path.write_text(text.replace(anchor,anchor+'\n'+note,1))

path=here/'translation-source/III/Ethica-Part-III-JA-Opening.tex'
text=path.read_text()
label='compositeIII56SourceRetainingCorrespondenceCannotFactorThroughSharedIdea'
if label not in text:
    anchor=r'{\footnotesize\texttt{\detokenize{ThroughIIIEmbodied.III56}}}\par'
    assert text.count(anchor)==1
    note=r'''
\Needspace{11\baselineskip}\textbf{共通モデルの照合}\par
第二部命題16の経路に戻ると、身体4への作用に実際に関与した外物108と外物120は、同じ知覚の観念に対応する。二つを異なる種類として数えるなら、その観念だけから二種類を復元することはできない。命題56の復元条件を満たすには、同じ観念に加えて、たとえば作用に関与した外物を区別する記録が必要である。これは二つの外物が同じ喜びの作用因だという主張ではない。\par
{\footnotesize CompositeRecallInventory.lean}\\
{\footnotesize\texttt{\detokenize{compositeIII56SourceRetainingCorrespondenceCannotFactorThroughSharedIdea}}}\par
'''
    path.write_text(text.replace(anchor,anchor+'\n'+note,1))

path=here/'translation-source/III/Ethica-Part-III-JA-Opening.tex'
text=path.read_text()
label='compositeIII59ConclusionDoesNotSupplyV34PassionAtThisSadness'
if label not in text:
    anchor=r'{\footnotesize\texttt{\detokenize{ThroughIIIEmbodied.III59}}}\par'
    assert text.count(anchor)==1
    note=r'''
\Needspace{13\baselineskip}\textbf{共通モデルの照合}\par
命題59の結論は「能動する悲しみがない」と同値であり、このモデルでは成り立つ。実際に記録された悲しみ52が当人の本性だけから従わないためである。しかし、その悲しみを当人が部分原因となる受動と分類できるとは限らない。第五部命題34の経路でも、同じ悲しみ52に受動の分類を与えることはできない。身体が存続し、同じ知的愛を保つことは、この不足を埋めない。\par
{\footnotesize ActiveAffectAudit.lean / \texttt{\detokenize{ThroughIIIEmbodied.III59IffExcludesActiveSadness}}}\\
{\footnotesize\texttt{\detokenize{compositeIII59ConclusionDoesNotSupplyV34PassionAtThisSadness}}}\par
'''
    path.write_text(text.replace(anchor,anchor+'\n'+note,1))

path=here/'translation-source/III/Ethica-Part-III-JA-Opening.tex'
text=path.read_text()
label='compositeIII58ActualAdequateReflectionStillNeedsAffectLink'
if label not in text:
    anchor=r'{\footnotesize\texttt{\detokenize{ThroughIIIEmbodied.III58}}}\par'
    assert text.count(anchor)==1
    note=r'''
\Needspace{10\baselineskip}\textbf{共通モデルの照合}\par
第二部命題43で反省される十全な観念と、その同じ観念に由来する能動106を保つ。第三部命題6による自己保存の努力も成り立つ。それでも、この時点の喜び51と欲望の対象120は能動の作用ではない。十全な観念・反省・努力だけから、それらに由来する喜びや欲望が得られるわけではない。\par
{\footnotesize CompositeRecallInventory.lean}\\
{\footnotesize\texttt{\detokenize{compositeIII58ActualAdequateReflectionStillNeedsAffectLink}}}\par
'''
    path.write_text(text.replace(anchor,anchor+'\n'+note,1))

path=here/'translation-source/IV/Ethica-Part-IV-JA-Reading.tex'
text=path.read_text()
label='compositeIV53IV54NegativeEthicalClaimsNeedNotInferPassion'
if label not in text:
    anchor=r'{\footnotesize\texttt{\detokenize{ThroughIIIEmbodied.IV53}}}\par'
    assert text.count(anchor)==1
    note=r'''
\Needspace{11\baselineskip}\textbf{補完を弱めた経路}\par
第三部命題59の結論から、当の悲しみが能動ではないと分かる。第四部命題24で用いる条件では、徳も理性に基づく行為も、その同じ作用が能動であることを要する。したがって当の悲しみについて、徳と理性的な由来をともに否定できる。悲しみ自体を受動と分類する前提は、この二つの否定には要らない。命題54の「二重に不幸」を示すには、先の欲望と後の悲しみが当の行為にどう関与したかも、別に確かめる必要がある。\par
{\footnotesize\texttt{\detokenize{ThroughIIIEmbodied.noVirtueOrReasonFromIII59Conclusion}}}\\
{\footnotesize\texttt{\detokenize{compositeIV53IV54NegativeEthicalClaimsNeedNotInferPassion}}}\par
'''
    path.write_text(text.replace(anchor,anchor+'\n'+note,1))

path=here/'translation-source/IV/Ethica-Part-IV-JA-Reading.tex'
text=path.read_text()
label='compositeIV63RegisteredFearNotThisRationalMotive'
if label not in text:
    a=r'{\footnotesize\texttt{\detokenize{ThroughIIIEmbodied.IV63}}}\par'
    b=r'{\footnotesize\texttt{\detokenize{ThroughIIIEmbodied.IV67}}}\par'
    assert text.count(a)==text.count(b)==1
    first=r'''
\Needspace{10\baselineskip}\textbf{補完を弱めた経路}\par
すでにある悲しみ52に未来の像、結果の疑い、感情の不安定さを結びつけ、恐れとして分類する。この日付と疑いは、悲しみそのものからは導かない。第三部命題59の結論と第四部命題24の能動条件から、当の恐れは理性的な動機ではない。受動の認定までは用いない。\par
{\footnotesize\texttt{\detokenize{compositeIV63RegisteredFearNotThisRationalMotive}}}\par
'''
    second=r'''
\Needspace{10\baselineskip}\textbf{補完を弱めた経路}\par
理性だけで行うと仮定した場面では、もし恐れに動かされたなら、その同じ動機が理性的でなければならない。命題63の別経路がこれを排除する。死についての像や認識を持つことまで排除するのではない。また、何を直接に求めるかを示す積極的な部分は、元の証明木の別経路に従う。\par
{\footnotesize\texttt{\detokenize{ThroughIIIEmbodied.IV67NoFearAsThisMotiveFromIII59}}}\par
'''
    path.write_text(text.replace(a,a+'\n'+first,1).replace(b,b+'\n'+second,1))

path=here/'translation-source/IV/Ethica-Part-IV-JA-Reading.tex'
text=path.read_text()
import re
iv53_superseded_scope_block=r'\\Needspace\{12\\baselineskip\}\\textbf\{理性を否定するのは、同じ悲しみについてだけ\}.*?\\texttt\{\\detokenize\{SelfLimitationAffects\.lean / noVirtueOrReasonInThisSadEffect\}\}\}\\par'
text=re.sub(iv53_superseded_scope_block,'',text,count=1,flags=re.S)
a=r'{\footnotesize\texttt{\detokenize{compositeIV53IV54NegativeEthicalClaimsNeedNotInferPassion}}}\par'
b=r'この判定は同じ悲しみに限る。別の作用について同じ人が理性的であることを否定せず、共通モデルの悲しみ52が自分の無力から生じたことも仮定しない。\par'
if b not in text:
    assert text.count(a)==1
    text=text.replace(a,a+'\n'+b,1)
path.write_text(text)

path=here/'translation-source/V/Ethica-Part-V-JA-Reading.tex'
text=path.read_text()
label='compositeV18SameOriginExcludesOnlyThatSadnessWithoutPassiveBridge'
if label not in text:
    anchor=r'{\footnotesize\texttt{\detokenize{ThroughIIIEmbodied.V18}}}\par'
    assert text.count(anchor)==1
    note=r'''
\Needspace{10\baselineskip}\textbf{補完を弱めた経路}\par
第三部命題59の結論と命題1から、十全な観念で説明される同じ作用は悲しみではない。その悲しみをあらかじめ受動と分類する必要はない。共通モデルでは神の共通性を捉える観念に由来する能動106でこの推論が通るが、別の悲しみ52は同じ人に残る。神についての十全な理解があるだけでは、当の悲しみがその理解に由来するとは言えない。\par
{\footnotesize\texttt{\detokenize{ThroughIIIEmbodied.V18FromIII59Conclusion}}}\\
{\footnotesize\texttt{\detokenize{compositeV18SameOriginExcludesOnlyThatSadnessWithoutPassiveBridge}}}\par
'''
    path.write_text(text.replace(anchor,anchor+'\n'+note,1))

path=here/'translation-source/V/Ethica-Part-V-JA-Reading.tex'
text=path.read_text()
label='compositeV18GeneralAcquaintanceDoesNotAdequatelyExplainThisAttribution'
if label not in text:
    anchor=r'{\footnotesize\texttt{\detokenize{compositeV18SameOriginExcludesOnlyThatSadnessWithoutPassiveBridge}}}\par'
    assert text.count(anchor)==1
    note=r'''
比較のため、同じ悲しみ52を神に帰すという表象上の記録だけを加える。神についての十全な観念はそのまま成立するが、その観念が悲しみ52の原因を十全に説明するという条件は成立しない。この比較は、単なる帰属と十全な因果説明を区別するものであり、神が新しく作用したとは仮定しない。\par
{\footnotesize\texttt{\detokenize{compositeV18GeneralAcquaintanceDoesNotAdequatelyExplainThisAttribution}}}\par
'''
    path.write_text(text.replace(anchor,anchor+'\n'+note,1))

path=here/'translation-source/V/Ethica-Part-V-JA-Reading.tex'
text=path.read_text()
label='dualV20SharedGoodAndConcernDoNotSupplyThisJointContribution'
if label not in text:
    anchor=r'{\footnotesize\texttt{\detokenize{ThroughIIIEmbodied.V20}}}\par'
    assert text.count(anchor)==1
    note=r'''
\Needspace{12\baselineskip}\textbf{共有と原因の追加を区別する}\par
第四部命題36の経路で二人が同じ最高の認識対象を得る。命題37を検査した二人の事例には、相手の善を目指す行為と、相手自身の理性的な働きもある。それでも相手や相手の働きが、この人物の作用106の原因になるわけではない。認識対象を共有することと、ある感情の作用に新しい原因が加わることは別であり、命題8による強さの比較には後者を示す必要がある。\par
{\footnotesize\texttt{\detokenize{dualV20SharedGoodAndConcernDoNotSupplyThisJointContribution}}}\par
'''
    path.write_text(text.replace(anchor,anchor+'\n'+note,1))

path=here/'translation-source/V/Ethica-Part-V-JA-Reading.tex'
text=path.read_text()
label='compositeV08ActualContributorCanEnterThePositiveComparison'
if label not in text:
    anchor=r'{\footnotesize\texttt{\detokenize{ThroughIIIEmbodied.V08}}}\par'
    assert text.count(anchor)==1
    note=r'''
\Needspace{12\baselineskip}\textbf{共同原因を実際に確認した比較}\par
身体4の同じ作用について、外物120と外物108はいずれも実際に作用する原因である。外物120だけを記録した比較と、外物108を含む比較を、第五部命題8に渡す。強さをここで指定した二つの原因の数とする場合は、外物108を加えた側が優る。実際の二つの感情を測定したわけではなく、愛の強さが人数に比例するという結論でもない。\par
{\footnotesize\texttt{\detokenize{compositeV08ActualContributorCanEnterThePositiveComparison}}}\par
'''
    text=text.replace(anchor,anchor+'\n'+note,1)
import re
text=re.sub(r'\\Needspace\{7\\baselineskip\}\\textbf\{十全な観念で説明されるのは、どの作用か\}\\par.*?\\texttt\{\\detokenize\{CausalUnderstandingOfAffects\.lean / V18SameAdequateOriginExcludesSadness\}\}\}\\par','',text,count=1,flags=re.S)
path.write_text(text)

path=here/'translation-source/V/Ethica-Part-V-JA-Reading.tex'
text=path.read_text()
label='compositeV08SameContributorNeedsPositiveWeightInTheComparison'
if label not in text:
    anchor=r'{\footnotesize\texttt{\detokenize{compositeV08ActualContributorCanEnterThePositiveComparison}}}\par'
    assert text.count(anchor)==1
    note=r'''
この数の比較を、原因ごとに非負の重みを付けて足し合わせる場合に広げた。もとの重みを保つなら、増加するのは加わった原因の中に、その比較で正の重みを持つものがある場合に限る。同じ外物108が身体に実際に作用しても、感情の強さを比べる尺度での重みがゼロなら、加算値は増えない。加算で表せること自体も解釈上の条件である。\par
{\footnotesize\texttt{\detokenize{ThroughIIIEmbodied.V08AdditiveNewCauseExactlyPositive}}}\\
{\footnotesize\texttt{\detokenize{compositeV08SameContributorNeedsPositiveWeightInTheComparison}}}\par
'''
    path.write_text(text.replace(anchor,anchor+'\n'+note,1))

path=here/'translation-source/V/Ethica-Part-V-JA-Reading.tex'
text=path.read_text()
label='compositeV20SameObjectDepictionSuppliesAdditionalSupportOnly'
if label not in text:
    anchor=r'{\footnotesize\texttt{\detokenize{ThroughIIIEmbodied.V20}}}\par'
    assert text.count(anchor)==1
    note=r'''
\Needspace{12\baselineskip}\textbf{原文の経路：想像された同じ絆}\par
第五部命題20がこの箇所で引くのは第三部命題31であり、第五部命題8ではない。命題31では、すでに愛しているものを他者も愛すると思い浮かべると、同じ愛を支える理由が加わる。共通モデルでは、同じ相手の楽しそうな像と自分の喜びを保ち、相手が楽しんでいるものを同じ対象だと捉える条件だけを比較した。その条件があれば、同じ対象への愛を支える記録が加わる。なければ、相手が喜んでいると想像することだけでは、当の愛を支える記録にはならない。これは感情の数や強さを測る証明ではない。\par
{\footnotesize\texttt{\detokenize{compositeV20SameObjectDepictionSuppliesAdditionalSupportOnly}}}\par
'''
    path.write_text(text.replace(anchor,anchor+'\n'+note,1))

path=here/'translation-source/V/Ethica-Part-V-JA-Reading.tex'
text=path.read_text()
label='ThroughIIIEmbodied.V20SameGoodImaginedSupport'
if label not in text:
    anchor=r'{\footnotesize\texttt{\detokenize{compositeV20SameObjectDepictionSuppliesAdditionalSupportOnly}}}\par'
    assert text.count(anchor)==1
    note=r'''
\begin{equation*}\footnotesize
\inferrule{\text{第三部命題31}}
 {\substack{\text{既存の同じ善への愛とその支え}\\
  \text{他者の喜びを描き、その喜びが同じ善に向く}}}
 {\substack{\text{同じ愛を保ち、従来の支えを保つ}\\
  \text{想像した他者から、その同じ愛への支えが加わる}}}
\end{equation*}
{\footnotesize 第三部命題31を直接呼ぶ経路：\texttt{\detokenize{ThroughIIIEmbodied.V20SameGoodImaginedSupport}}}\par
'''
    path.write_text(text.replace(anchor,anchor+'\n'+note,1))

path=here/'translation-source/V/Ethica-Part-V-JA-Reading.tex'
text=path.read_text()
label='ThroughIIIEmbodied.V20NoJealousyThroughV18'
if label not in text:
    anchor=r'{\footnotesize 第三部命題31を直接呼ぶ経路：\texttt{\detokenize{ThroughIIIEmbodied.V20SameGoodImaginedSupport}}}\par'
    assert text.count(anchor)==1
    note=r'''
\Needspace{11\baselineskip}\textbf{原文の経路：嫉妬を排除する根拠}\par
第三部命題35の備考によれば、嫉妬には、愛する対象への憎しみと相手への妬みが必要である。第五部命題18を適用すると、同じ十全な理解に由来する作用について、当の対象への憎しみを排除できる。この経路では、非競合性を別に仮定しない。別の対象への嫉妬や、当の十全な理解に由来しない感情までは排除しない。\par
\begin{equation*}\footnotesize
\inferrule{\text{第三部命題35備考と第五部命題18}}
 {\text{嫉妬には同じ愛する対象への憎しみが要る}\quad
  \text{その憎しみが当の十全な理解に由来することはない}}
 {\text{この範囲での嫉妬は成立しない}}
\end{equation*}
{\footnotesize\texttt{\detokenize{ThroughIIIEmbodied.V20NoJealousyThroughV18}}}\par
'''
    path.write_text(text.replace(anchor,anchor+'\n'+note,1))

path=here/'translation-source/V/Ethica-Part-V-JA-Reading.tex'
text=path.read_text()
label='compositeV20NoEnvyInThisJoyDoesNotExcludeTheOtherSadResponse'
if label not in text:
    anchor=r'{\footnotesize\texttt{\detokenize{ThroughIIIEmbodied.V20NoJealousyThroughV18}}}\par'
    assert text.count(anchor)==1
    note=r'''
\Needspace{12\baselineskip}\textbf{妬みを排除できる範囲}\par
感情定義23によれば、妬みには他者の幸福から生じる悲しみが含まれる。同じ反応が喜びなら、その反応は妬みの悲しみではない。ただし第四部命題37の「他者にも善を望む」は、それだけで当の反応が喜びだという条件にはならない。共通モデルでは、同じ人の別々の反応51と52が、相手の喜びを描きながら、それぞれ喜びと悲しみになる。二例を同じ善のラベルで比較するが、その善の同一性は追加のラベル付けであって、元の像から導いたものではない。反証するのは、ある反応で妬みの悲しみを排除すれば、別の反応でもそれが排除されるという拡張である。\par
{\footnotesize\texttt{\detokenize{ThroughIIIEmbodied.V20NoEnvyInThisEnjoyedResponse}}}\\
{\footnotesize\texttt{\detokenize{compositeV20NoEnvyInThisJoyDoesNotExcludeTheOtherSadResponse}}}\par
'''
    path.write_text(text.replace(anchor,anchor+'\n'+note,1))

path=here/'translation-source/V/Ethica-Part-V-JA-Reading.tex'
text=path.read_text()
label='ThroughIIIEmbodied.V20SupportAtMatchedImitatedEpisode'
if label not in text:
    anchor=r'{\footnotesize 第三部命題31を直接呼ぶ経路：\texttt{\detokenize{ThroughIIIEmbodied.V20SameGoodImaginedSupport}}}\par'
    assert text.count(anchor)==1
    note=r'''
\Needspace{9\baselineskip}\textbf{中立性が必要なのはどこか}\par
第三部命題27から模倣反応を導く経路では、想像する相手に対して中立であることを使う。一方、同一の像・対象に結びつく模倣反応がすでに喜びとして確認できているなら、その喜びが先の愛を支える段階では中立性を使わない。中立でない人にも模倣の喜びが必ず生じる、という意味ではない。\par
{\footnotesize\texttt{\detokenize{ThroughIIIEmbodied.V20SupportAtMatchedImitatedEpisode}}}\par
'''
    path.write_text(text.replace(anchor,anchor+'\n'+note,1))

path=here/'translation-source/V/Ethica-Part-V-JA-Reading.tex'
text=path.read_text()
label='ThroughIIIEmbodied.V19FeasibilityPremiseIffNoAim'
if label not in text:
    anchor=r'{\footnotesize\texttt{\detokenize{CausalUnderstandingOfAffects.lean / V19NoOrdinaryReturn}}}\par'
    assert text.count(anchor)==1
    note=r'''
\Needspace{10\baselineskip}\textbf{補完前提は独立した根拠になるか}\par
命題17の系により通常の返礼が成立しないとき、「返礼を求めるなら返礼が実現する」は「返礼を求めない」と同値である。この補完で条件付き証明は書けるが、原文の結論を独立に裏づける前提にはならない。有限な相手については、第三部命題33で返礼を求める意図が生まれても、相手による返礼が実現しない事例を、同じ共通モデルで確認した。この事例は神に対する意図を実証するものではない。原文が命題19と命題28を引いて論じるのは、返礼を求めることが、同じ愛する対象を失うことまで求めると言えるかである。\par
{\footnotesize\texttt{\detokenize{ThroughIIIEmbodied.V19FeasibilityPremiseIffNoAim}}}\\
{\footnotesize\texttt{\detokenize{compositeIII33ReciprocalAimDoesNotEntailActualReturn}}}\par
'''
    path.write_text(text.replace(anchor,anchor+'\n'+note,1))

path=here/'translation-source/V/Ethica-Part-V-JA-Reading.tex'
text=path.read_text()
label='EthicaPartV.Extended.V19OpposingAimsFromRepresentedLoss'
if label not in text:
    anchor=r'{\footnotesize\texttt{\detokenize{CausalUnderstandingOfAffects.lean / V19NoOrdinaryReturn}}}\par'
    assert text.count(anchor)==1
    note=r'''
\Needspace{13\baselineskip}\textbf{原文の三つの引用でどこまで導けるか}\par
第五部命題17の系で、神が通常の感情として返礼することは除かれる。それでも返礼を求める人が、求める結果を「同じ愛する対象の喪失」として表象するなら、第三部命題19から悲しみが導かれる。その悲しみを同じ結果に帰し、それを取り除く手段が表象されるなら、第三部命題28から、今度はその結果を取り除こうとする意図が導かれる。\par
\begin{equation*}
\frac{\text{返礼を求める}\quad\text{同じ結果を喪失として表象する}\quad\text{悲しみと除去手段の対応}}
     {\text{その結果を生じさせる意図}\quad\land\quad\text{その結果を取り除く意図}}
\;\scriptstyle\text{第三部命題19・28}
\end{equation*}
この両立そのものは論理的矛盾ではない。有限な例では、同じ対象への相反する二つの感情から、働きかけと除去の両方の意図が成り立つ。その二つを同じ一貫した目的のもとでは両立させない、という局所条件を置く場合に、返礼を求めないという結論が出る。\par
{\footnotesize\texttt{\detokenize{EthicaPartV.Extended.V19OpposingAimsFromRepresentedLoss}}}\\
{\footnotesize\texttt{\detokenize{compositeIII28OppositeAimsCanCoexistAtOneTarget}}}\par
\Needspace{9\baselineskip}\textbf{第三部命題5で二つの意図を排除できるか}\par
二つの意図が同じ担い手の二つの作用として現れ、一方の作用が他方を破壊するなら、第三部命題5でその同時の成立を排除できる。これは原文が挙げていない補助経路である。有限な比較では、二つの意図は併存し、確認した二つの感情のどちらも他方の破壊因ではなかった。また、第四部命題7は感情が抑えられたときに必要となる、より強い反対の感情を示す。二つの意図が反対だというだけで、一方が他方を抑えたとは言えない。\par
{\footnotesize\texttt{\detokenize{EthicaPartV.Extended.V19LocalCoherenceThroughIII05}}}\\
{\footnotesize\texttt{\detokenize{compositeIII28OppositeAimsDoNotWitnessDestruction}}}\par
'''
    text=text.replace(anchor,anchor+'\n'+note,1)
section_start=r'\subsection*{命題19}'
section_end=r'\subsection*{命題20}'
start=text.index(section_start)
end=text.index(section_end,start+len(section_start))
v19=text[start:end]
a=r'\textbf{論証の判定}\quad '
b=r'\textbf{証明の訳}\quad '
assert v19.count(a)==1 and v19.count(b)==1
sentence=r'命題17の系で、神から通常の感情としての返礼がないことは導ける。主式の第二の結論を得るために置いた補完前提は、ここでは結論と同値になる。原文に沿う第三部命題19・28の経路では、返礼を求める結果を同じ愛する対象の喪失として表象するなら、さらにその結果を避けようとする意図が導ける。そこから返礼を求める意図自体を排除する条件を、以下に分けて示す。どの経路も知的愛の不在を意味しない。\par'
a1=v19.index(a)+len(a)
a2=v19.index(b,a1)
v19=v19[:a1]+sentence+'\n\n'+v19[a2:]
v19=v19.replace(r'\textbf{Lean経路の証明木}',r'\textbf{補完前提を置くLean経路の証明木}',1)
path.write_text(text[:start]+v19+text[end:])

path=here/'translation-source/V/Ethica-Part-V-JA-Reading.tex'
text=path.read_text()
label='compositeV15RealizedAdequateEffectStillNeedsJoyAndCauseReports'
if label not in text:
    a=r'{\footnotesize\texttt{\detokenize{ThroughIIIEmbodied.V15}}}\par'
    assert text.count(a)==1
    n=r'''
\Needspace{12\baselineskip}\textbf{理解された作用・喜び・その原因を区別する}\par
二つの身体作用のそれぞれに十全な共通側面と神への依存が認められても、同じ時点の喜びの記録は51だけである。喜びの強さが厳密な順序なら、同じ反応を二度数えて強弱をつけることはできない。\par
別の比較では、十全な観念に由来する能動106をそのままに、当人がそれを喜びとして経験することと、その原因を神として表象することを、別々に登録した。当の作用を感情定義6の意味で神へ向かう愛と判定できるのは、両方がそろう場合に限る。これは神が外からその感情を生起させたことや、その喜びが実際に自己理解から生まれたこと、第五部命題32の系の知的愛までは示さない。\par
{\footnotesize\texttt{\detokenize{compositeV15AdequateAspectsDoNotGiveTwoStrictlyOrderedJoys}}}\\
{\footnotesize\texttt{\detokenize{compositeV15RealizedAdequateEffectStillNeedsJoyAndCauseReports}}}\par
'''
    path.write_text(text.replace(a,a+'\n'+n,1))

path=here/'translation-source/III/Ethica-Part-III-JA-Opening.tex'
text=path.read_text()
label='compositeIII53MediatedSelfActCanBeExperiencedWithoutItsJoy'
if label not in text:
    a=r'\subsection*{命題54}'
    assert text.count(a)==1
    n=r'''
\Needspace{12\baselineskip}\textbf{力の増加と、この自己観察に由来する喜び}\par
証明では自己を観察するときに、より大きな完全性への移行を前提としている（CNR 5045–5051行、\emph{supponitur}）。同じ自己観察の観念が作用を生み、思惟する力の全体が増しても、その作用の寄与まで正であるとは限らない。共通モデルでは、同じ身体知覚についての反省219が能動106を生み、全体の力も増すが、その作用を経験したと登録しても、当の作用の寄与を元の中立のまま保てる。この例で確認した自己認識は身体変状を通じたものであり、同じ反省が自分の働く力を主題にしていることまで示したわけではない。\par
量を加算して比較する場合、当の感情と他の感情の寄与を合わせたものが全体の増分なら、当の感情が喜びであるためには、その増分が他の寄与を上回ることが必要十分である（当の感情が実際に経験されている場合）。例えば他の寄与が正でなく全体が増したなら、この条件を満たす。この加算と原因への割り当ては、引用された第二部命題19・23からは出ない。\par
{\footnotesize\texttt{\detokenize{EthicaPartIII.AssociatedPower.III53JoyCriterionForAttributedAdvance}}}\\
{\footnotesize\texttt{\detokenize{compositeIII53MediatedSelfActCanBeExperiencedWithoutItsJoy}}}\par

'''
    # Put the paragraph before the next section's spacing control.
    b=r'\Needspace{8\baselineskip}'+a
    if text.count(b)==1:
        text=text.replace(b,n+b,1)
    else:
        text=text.replace(a,n+a,1)
    path.write_text(text)

path=here/'translation-source/V/Ethica-Part-V-JA-Reading.tex'
text=path.read_text()
label='compositeV15OneReflectedTokenCannotRankBothOperations'
if label not in text:
    a=r'{\footnotesize\texttt{\detokenize{compositeV15RealizedAdequateEffectStillNeedsJoyAndCauseReports}}}\par'
    assert text.count(a)==1
    n=r'''
\Needspace{11\baselineskip}\textbf{「理解が深いほど」の比較に要るもの}\par
共通モデルでは、身体の二つの作用とそれぞれに関与する外物108・120は区別できる。しかし第二部命題22の経路で得た反省の観念はどちらも219であり、その観念だけを採点して二つの理解に異なる明晰さを与えることはできない。作用や時点に関する情報を別に使う比較は、ここでは排除しない。\par
また、二つの経験された喜びを同じ尺度で比べる際、全体の増分を $\Delta_x,\Delta_y$、それぞれ他の作用の寄与を $r_x,r_y$ とする。増分が当の喜びの寄与 $c_x,c_y$ と他の寄与とに分かれるなら、次が成り立つ。
\begin{equation*}
 c_x<c_y\quad\Longleftrightarrow\quad r_y-r_x<\Delta_y-\Delta_x .
\end{equation*}
全体の増分が大きいだけでは足りない。両方を同じ神に帰して得た愛の強さを比べるには、喜びの強さを愛の強さへ移す条件も別に要る。\par
{\footnotesize\texttt{\detokenize{compositeV15OneReflectedTokenCannotRankBothOperations}}}\\
{\footnotesize\texttt{\detokenize{EthicaPartIII.AssociatedPower.III53StrictContributionOrderAfterOtherEffects}}}\par
'''
    path.write_text(text.replace(a,a+'\n'+n,1))
