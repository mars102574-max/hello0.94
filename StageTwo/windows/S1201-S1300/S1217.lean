import Direct300.Schedule

namespace Direct300.S1217

def slice : Slice := ⟨4582498808, 4586084053, 14154517449, 14166162460, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 224078 := by decide +kernel

def plan : Schedule 4582498808 4586084053 14154517449 14166162460 :=
  .leaf slice bounds.1

end Direct300.S1217
