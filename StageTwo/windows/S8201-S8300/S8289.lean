import Direct300.Schedule

namespace Direct300.S8289

def slice : Slice := ⟨28551531189, 28554821227, 96503870959, 96515514907, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 205628 := by decide +kernel

def plan : Schedule 28551531189 28554821227 96503870959 96515514907 :=
  .leaf slice bounds.1

end Direct300.S8289
