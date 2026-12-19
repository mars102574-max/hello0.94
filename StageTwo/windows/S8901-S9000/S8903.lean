import Direct300.Schedule

namespace Direct300.S8903

def slice : Slice := ⟨30568488919, 30571768890, 103653255891, 103664899844, 11643953⟩

theorem bounds : slice.Valid ∧ slice.pages = 204999 := by decide +kernel

def plan : Schedule 30568488919 30571768890 103653255891 103664899844 :=
  .leaf slice bounds.1

end Direct300.S8903
