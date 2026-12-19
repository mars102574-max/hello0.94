import Direct300.Schedule

namespace Direct300.S8232

def slice : Slice := ⟨28363970771, 28367261784, 95840165843, 95851809790, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 205689 := by decide +kernel

def plan : Schedule 28363970771 28367261784 95840165843 95851809790 :=
  .leaf slice bounds.1

end Direct300.S8232
