import Direct300.Schedule

namespace Direct300.S6345

def slice : Slice := ⟨22120343748, 22123671981, 73868033313, 73879677263, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 208015 := by decide +kernel

def plan : Schedule 22120343748 22123671981 73868033313 73879677263 :=
  .leaf slice bounds.1

end Direct300.S6345
