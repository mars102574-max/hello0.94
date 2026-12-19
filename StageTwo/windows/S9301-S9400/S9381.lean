import Direct300.Schedule

namespace Direct300.S9381

def slice : Slice := ⟨32134550023, 32137822663, 109219063710, 109230707658, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 204540 := by decide +kernel

def plan : Schedule 32134550023 32137822663 109219063710 109230707658 :=
  .leaf slice bounds.1

end Direct300.S9381
