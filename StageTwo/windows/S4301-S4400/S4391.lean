import Direct300.Schedule

namespace Direct300.S4391

def slice : Slice := ⟨15567652776, 15571035058, 51115756174, 51127400125, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 211393 := by decide +kernel

def plan : Schedule 15567652776 15571035058 51115756174 51127400125 :=
  .leaf slice bounds.1

end Direct300.S4391
