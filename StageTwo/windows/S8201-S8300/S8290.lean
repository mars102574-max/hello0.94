import Direct300.Schedule

namespace Direct300.S8290

def slice : Slice := ⟨28554821227, 28558111248, 96515514907, 96527158857, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205627 := by decide +kernel

def plan : Schedule 28554821227 28558111248 96515514907 96527158857 :=
  .leaf slice bounds.1

end Direct300.S8290
