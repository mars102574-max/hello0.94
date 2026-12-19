import Direct300.Schedule

namespace Direct300.S7232

def slice : Slice := ⟨25063957495, 25067266921, 84196216434, 84207860386, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 206840 := by decide +kernel

def plan : Schedule 25063957495 25067266921 84196216434 84207860386 :=
  .leaf slice bounds.1

end Direct300.S7232
