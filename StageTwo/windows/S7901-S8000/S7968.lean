import Direct300.Schedule

namespace Direct300.S7968

def slice : Slice := ⟨27494535335, 27497830963, 92766163200, 92777807149, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205977 := by decide +kernel

def plan : Schedule 27494535335 27497830963 92766163200 92777807149 :=
  .leaf slice bounds.1

end Direct300.S7968
