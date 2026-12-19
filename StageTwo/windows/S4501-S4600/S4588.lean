import Direct300.Schedule

namespace Direct300.S4588

def slice : Slice := ⟨16233316819, 16236692567, 53409614206, 53421258156, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 210985 := by decide +kernel

def plan : Schedule 16233316819 16236692567 53409614206 53421258156 :=
  .leaf slice bounds.1

end Direct300.S4588
