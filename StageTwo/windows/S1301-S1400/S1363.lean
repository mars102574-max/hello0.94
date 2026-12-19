import Direct300.Schedule

namespace Direct300.S1363

def slice : Slice := ⟨5104549747, 5108116144, 15854688826, 15866333835, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 222900 := by decide +kernel

def plan : Schedule 5104549747 5108116144 15854688826 15866333835 :=
  .leaf slice bounds.1

end Direct300.S1363
