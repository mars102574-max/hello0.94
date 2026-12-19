import Direct300.Schedule

namespace Direct300.S2621

def slice : Slice := ⟨9517244856, 9520706178, 30504110685, 30515755696, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 216333 := by decide +kernel

def plan : Schedule 9517244856 9520706178 30504110685 30515755696 :=
  .leaf slice bounds.1

end Direct300.S2621
