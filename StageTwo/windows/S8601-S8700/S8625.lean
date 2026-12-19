import Direct300.Schedule

namespace Direct300.S8625

def slice : Slice := ⟨29656038256, 29659322689, 100416237957, 100427881910, 11643953⟩

theorem bounds : slice.Valid ∧ slice.pages = 205278 := by decide +kernel

def plan : Schedule 29656038256 29659322689 100416237957 100427881910 :=
  .leaf slice bounds.1

end Direct300.S8625
