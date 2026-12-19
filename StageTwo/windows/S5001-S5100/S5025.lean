import Direct300.Schedule

namespace Direct300.S5025

def slice : Slice := ⟨17705534464, 17708896746, 58498020097, 58509664049, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 210143 := by decide +kernel

def plan : Schedule 17705534464 17708896746 58498020097 58509664049 :=
  .leaf slice bounds.1

end Direct300.S5025
