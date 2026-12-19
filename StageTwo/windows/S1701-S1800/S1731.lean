import Direct300.Schedule

namespace Direct300.S1731

def slice : Slice := ⟨6409491917, 6413019188, 20140052298, 20151697306, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 220455 := by decide +kernel

def plan : Schedule 6409491917 6413019188 20140052298 20151697306 :=
  .leaf slice bounds.1

end Direct300.S1731
