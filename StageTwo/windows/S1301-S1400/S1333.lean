import Direct300.Schedule

namespace Direct300.S1333

def slice : Slice := ⟨4997500895, 5001070979, 15505338544, 15516983552, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 223131 := by decide +kernel

def plan : Schedule 4997500895 5001070979 15505338544 15516983552 :=
  .leaf slice bounds.1

end Direct300.S1333
