import Direct300.Schedule

namespace Direct300.S5954

def slice : Slice := ⟨20817218664, 20820556115, 69315249096, 69326893046, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 208591 := by decide +kernel

def plan : Schedule 20817218664 20820556115 69315249096 69326893046 :=
  .leaf slice bounds.1

end Direct300.S5954
