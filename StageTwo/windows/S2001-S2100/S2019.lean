import Direct300.Schedule

namespace Direct300.S2019

def slice : Slice := ⟨7421694617, 7425197136, 23493815012, 23505460019, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 218908 := by decide +kernel

def plan : Schedule 7421694617 7425197136 23493815012 23505460019 :=
  .leaf slice bounds.1

end Direct300.S2019
