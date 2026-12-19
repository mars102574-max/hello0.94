import Direct300.Schedule

namespace Direct300.S5838

def slice : Slice := ⟨20429907561, 20433247874, 67964550964, 67976194916, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 208770 := by decide +kernel

def plan : Schedule 20429907561 20433247874 67964550964 67976194916 :=
  .leaf slice bounds.1

end Direct300.S5838
