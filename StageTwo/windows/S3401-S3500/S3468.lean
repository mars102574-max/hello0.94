import Direct300.Schedule

namespace Direct300.S3468

def slice : Slice := ⟨12429798197, 12433216353, 40367433673, 40379078684, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 213635 := by decide +kernel

def plan : Schedule 12429798197 12433216353 40367433673 40379078684 :=
  .leaf slice bounds.1

end Direct300.S3468
