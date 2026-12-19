import Direct300.Schedule

namespace Direct300.S4615

def slice : Slice := ⟨16324450666, 16327825542, 53724000841, 53735644791, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 210930 := by decide +kernel

def plan : Schedule 16324450666 16327825542 53724000841 53735644791 :=
  .leaf slice bounds.1

end Direct300.S4615
