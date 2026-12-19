import Direct300.Schedule

namespace Direct300.S7154

def slice : Slice := ⟨24805761167, 24809072144, 83287988382, 83299632334, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 206937 := by decide +kernel

def plan : Schedule 24805761167 24809072144 83287988382 83299632334 :=
  .leaf slice bounds.1

end Direct300.S7154
