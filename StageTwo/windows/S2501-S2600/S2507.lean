import Direct300.Schedule

namespace Direct300.S2507

def slice : Slice := ⟨9122257592, 9125725867, 29176579611, 29188224621, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 216768 := by decide +kernel

def plan : Schedule 9122257592 9125725867 29176579611 29188224621 :=
  .leaf slice bounds.1

end Direct300.S2507
