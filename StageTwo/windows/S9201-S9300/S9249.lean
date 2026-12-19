import Direct300.Schedule

namespace Direct300.S9249

def slice : Slice := ⟨31702429955, 31705704578, 107682062389, 107693706337, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 204664 := by decide +kernel

def plan : Schedule 31702429955 31705704578 107682062389 107693706337 :=
  .leaf slice bounds.1

end Direct300.S9249
