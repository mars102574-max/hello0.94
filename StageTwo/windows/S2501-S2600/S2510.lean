import Direct300.Schedule

namespace Direct300.S2510

def slice : Slice := ⟨9132662229, 9136130317, 29211514639, 29223159651, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 216756 := by decide +kernel

def plan : Schedule 9132662229 9136130317 29211514639 29223159651 :=
  .leaf slice bounds.1

end Direct300.S2510
