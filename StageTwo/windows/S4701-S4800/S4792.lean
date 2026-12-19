import Direct300.Schedule

namespace Direct300.S4792

def slice : Slice := ⟨16921309283, 16924678578, 55784979887, 55796623834, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 210581 := by decide +kernel

def plan : Schedule 16921309283 16924678578 55784979887 55796623834 :=
  .leaf slice bounds.1

end Direct300.S4792
