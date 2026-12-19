import Direct300.Schedule

namespace Direct300.S5666

def slice : Slice := ⟨19854998857, 19858343528, 65961791666, 65973435616, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 209042 := by decide +kernel

def plan : Schedule 19854998857 19858343528 65961791666 65973435616 :=
  .leaf slice bounds.1

end Direct300.S5666
