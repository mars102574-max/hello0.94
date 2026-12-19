import Direct300.Schedule

namespace Direct300.S2416

def slice : Slice := ⟨8806379456, 8809853533, 28116883754, 28128528764, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 217130 := by decide +kernel

def plan : Schedule 8806379456 8809853533 28116883754 28128528764 :=
  .leaf slice bounds.1

end Direct300.S2416
