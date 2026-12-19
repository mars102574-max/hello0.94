import Direct300.Schedule

namespace Direct300.S2530

def slice : Slice := ⟨9202012153, 9205478997, 29444414830, 29456059837, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 216678 := by decide +kernel

def plan : Schedule 9202012153 9205478997 29444414830 29456059837 :=
  .leaf slice bounds.1

end Direct300.S2530
