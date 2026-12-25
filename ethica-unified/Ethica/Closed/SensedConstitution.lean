import Ethica.Closed.ConstitutivePerception
namespace EthicaClosed.ThroughIIConstitution
variable (F : ThroughIIConstitution)

/-- The witness-level content of II.13c is obtained from II.13 without
    an extra composition predicate. Present sensation is not a truth
    guarantee for whatever other properties an idea represents. -/
theorem II13cSensedConstitutivePair (h g : F.M.Thing) (human : F.N.human h)
    (actual : F.M.Exists h) (god : F.M.God g) :
    ∃ b j a, F.N.Body b ∧ F.M.Exists b ∧ F.N.sensedAffection h b a ∧
      F.N.primaryIdeaFor j h ∧ F.M.ideatum j = .existence b :=
  let ⟨b,a,j,body,finite,sensed,primary,tag,_⟩ :=
    EthicaPartII.Extended.II13BodyObject F.toThroughII.I F.toThroughII.II
      F.humanOrigin F.constitution F.partInIntellect F.finiteIdeas F.occurrences
      F.bodilyComposition h g human actual god
  ⟨b,j,a,body,finite.1,sensed,primary,tag⟩

end EthicaClosed.ThroughIIConstitution
#print axioms EthicaClosed.ThroughIIConstitution.II13cSensedConstitutivePair
