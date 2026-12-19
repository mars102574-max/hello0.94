import Direct300.Schedule

namespace Direct300.S4694

def slice : Slice := ⟨16590967334, 16594339691, 54643872846, 54655516795, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 210773 := by decide +kernel

def plan : Schedule 16590967334 16594339691 54643872846 54655516795 :=
  .leaf slice bounds.1

end Direct300.S4694
