import Ethica.Closed.IntuitiveActBoundaryAudit
import Ethica.Closed.IntellectualLoveAspects

namespace EthicaClosed.ThroughVEternalKnowledge
open EthicaPartII
variable (F : ThroughVEternalKnowledge)

/-- An II.43/V.27 reflection of this conclusion represents the
existence of its idea-mode. V.30's self and bodily recognitions
can instead be essence-indexed. The same subject need not use the
same token, and causal concomitance cannot be defined by equality
of these differently targeted ideas. -/
theorem V32ReflectionAndEternalRecognitionNeedNotUseOneToken
    (h b : F.M.Thing) (q reflection self episode : F.M.Idea)
    (human : F.N.human h) (actual : F.M.Exists h) (direct : F.N.directMindObject h b)
    (recognizesSelf : F.G.understandsThingUnderEternity h h self)
    (recognizesBody : F.G.understandsThingUnderEternity h b episode)
    (reflects : F.M.ideatum reflection = .existence (F.N.ideaMode q))
    (selfTag : F.M.ideatum self = .essence h)
    (bodyTag : F.M.ideatum episode = .essence b) :
    reflection ≠ self ∧ reflection ≠ episode ∧
      ∃ g, F.M.God g ∧ F.G.knowsGodThrough h g episode := by
  obtain ⟨g,hg,known,_⟩ := F.V30 h b episode self human actual direct recognizesSelf recognizesBody
  exact ⟨fun eq => EthicaTarget.noConfusion (reflects.symm.trans (eq.symm ▸ selfTag)),
    fun eq => EthicaTarget.noConfusion (reflects.symm.trans (eq.symm ▸ bodyTag)),g,hg,known⟩

end EthicaClosed.ThroughVEternalKnowledge

#print axioms EthicaClosed.ThroughVEternalKnowledge.V32ReflectionAndEternalRecognitionNeedNotUseOneToken
