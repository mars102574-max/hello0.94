import Direct300.Schedule

namespace Direct300.S4151

def slice : Slice := ⟨14754834871, 14758225866, 48320975114, 48332620124, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 211938 := by decide +kernel

def plan : Schedule 14754834871 14758225866 48320975114 48332620124 :=
  .leaf slice bounds.1

end Direct300.S4151
