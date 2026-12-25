import Ethica.Closed.ConstitutivePerception

namespace EthicaClosed.ThroughIIConstitution
open EthicaPartII
variable (F : ThroughIIConstitution)

/-- Lifts a body's identified parts to distinct existence-tagged ideas and their
    constitutive idea order. No premise about proper parts of an idea is used
    in the proof; the input C supplies only the root, part, and cause fields. -/
theorem II15OrderedPartsBeforeMereology (K : ContainmentBridges F.N)
    (W : BodyMotion F.N) (U : HumanBodyVocabulary W) (L : SixBodyPostulates U)
    (C : IdeaCompositionBridges U)
    (h g b : F.M.Thing) (j : F.M.Idea) (human : F.N.human h)
    (god : F.M.God g) (body : F.N.Body b) (direct : F.N.directMindObject h b)
    (tag : F.M.ideatum j = .existence b) :
    ∃ (parts : Fin U.minDiversity → F.M.Thing) (ideas : Fin U.minDiversity → F.M.Idea),
      (∀ a, U.bodyPartOf (parts a) b ∧ F.M.ideatum (ideas a) = .existence (parts a) ∧
        F.N.ideaConnection (ideas a) j ∧
        ∃ e root, F.M.ideatum e = .essence (parts a) ∧
          F.N.objectiveIncludedIn e root ∧ F.N.ideaRepresentsTemporalExistence e (parts a)) ∧
      (∀ a c, parts a = parts c → a = c) ∧ (∀ a c, ideas a = ideas c → a = c) := by
  obtain ⟨root,full,_,_⟩ := F.toThroughII.II03 g god
  have rg := C.b15RootRepresentsGodExistence g root god full
  obtain ⟨parts,members,unique⟩ := (L.post1NestedDiverseParts h b human direct body).1
  have witness (a : Fin U.minDiversity) :
      ∃ i, F.M.ideatum i = .existence (parts a) ∧ F.N.ideaConnection i j ∧
        ∃ e root, F.M.ideatum e = .essence (parts a) ∧
          F.N.objectiveIncludedIn e root ∧ F.N.ideaRepresentsTemporalExistence e (parts a) := by
    have part := (members a).1
    obtain ⟨_,existsP,duration,contained,e,i,re,ri⟩ :=
      C.b15PartsHaveDurationalAndEssentialWitnesses g b (parts a) god body part
    obtain ⟨inRoot,temporal⟩ := EthicaPartII.Extended.II08cConditional F.toThroughII.I
      F.toThroughII.II K g (parts a) root e god full rg re contained
    have edge := (EthicaPartII.Extended.II07Tagged F.toThroughII.I F.toThroughII.II
      (parts a) (.existence b) i j ri tag).mp (C.b15PartExertsConstitutiveCause b (parts a) body part existsP)
    exact ⟨i,ri,edge,e,root,re,inRoot,temporal existsP duration⟩
  classical
  let ideas (a : Fin U.minDiversity) := Classical.choose (witness a)
  have named a := (Classical.choose_spec (witness a)).1
  refine ⟨parts,ideas,fun a => ⟨(members a).1,Classical.choose_spec (witness a)⟩,unique,?_⟩
  intro a c eq
  exact unique a c (EthicaTarget.existence.inj ((named a).symm.trans ((congrArg F.M.ideatum eq).trans (named c))))

end EthicaClosed.ThroughIIConstitution
#print axioms EthicaClosed.ThroughIIConstitution.II15OrderedPartsBeforeMereology
