import Direct300.Schedule

namespace Direct300.S2554

def slice : Slice := ⟨9285199402, 9288664769, 29723895055, 29735540064, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 216586 := by decide +kernel

def plan : Schedule 9285199402 9288664769 29723895055 29735540064 :=
  .leaf slice bounds.1

end Direct300.S2554
