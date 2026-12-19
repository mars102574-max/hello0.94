import Direct300.Schedule

namespace Direct300.S2922

def slice : Slice := ⟨10556519879, 10559964316, 34009258525, 34020903534, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 215278 := by decide +kernel

def plan : Schedule 10556519879 10559964316 34009258525 34020903534 :=
  .leaf slice bounds.1

end Direct300.S2922
