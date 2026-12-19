import Direct300.Schedule

namespace Direct300.S8781

def slice : Slice := ⟨30168213559, 30171495469, 102232694065, 102244338015, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205120 := by decide +kernel

def plan : Schedule 30168213559 30171495469 102232694065 102244338015 :=
  .leaf slice bounds.1

end Direct300.S8781
