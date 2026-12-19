import Direct300.Schedule

namespace Direct300.S1732

def slice : Slice := ⟨6413019188, 6416546365, 20151697306, 20163342313, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 220449 := by decide +kernel

def plan : Schedule 6413019188 6416546365 20151697306 20163342313 :=
  .leaf slice bounds.1

end Direct300.S1732
