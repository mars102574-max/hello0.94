import Direct300.Schedule

namespace Direct300.S2539

def slice : Slice := ⟨9233211529, 9236677818, 29549219913, 29560864924, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 216644 := by decide +kernel

def plan : Schedule 9233211529 9236677818 29549219913 29560864924 :=
  .leaf slice bounds.1

end Direct300.S2539
