import Direct300.Schedule

namespace Direct300.S4272

def slice : Slice := ⟨15164885795, 15168272488, 49730021255, 49741666264, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 211669 := by decide +kernel

def plan : Schedule 15164885795 15168272488 49730021255 49741666264 :=
  .leaf slice bounds.1

end Direct300.S4272
