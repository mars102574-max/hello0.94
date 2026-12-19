import Direct300.Schedule

namespace Direct300.S2393

def slice : Slice := ⟨8726457665, 8729933246, 27849048536, 27860693545, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 217224 := by decide +kernel

def plan : Schedule 8726457665 8729933246 27849048536 27860693545 :=
  .leaf slice bounds.1

end Direct300.S2393
