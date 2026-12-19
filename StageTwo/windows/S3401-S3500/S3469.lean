import Direct300.Schedule

namespace Direct300.S3469

def slice : Slice := ⟨12433216353, 12436634464, 40379078684, 40390723690, 11645006⟩

theorem bounds : slice.Valid ∧ slice.pages = 213632 := by decide +kernel

def plan : Schedule 12433216353 12436634464 40379078684 40390723690 :=
  .leaf slice bounds.1

end Direct300.S3469
