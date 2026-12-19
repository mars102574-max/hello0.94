import Direct300.Schedule

namespace Direct300.S3459

def slice : Slice := ⟨12399032818, 12402451369, 40262628589, 40274273598, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 213660 := by decide +kernel

def plan : Schedule 12399032818 12402451369 40262628589 40274273598 :=
  .leaf slice bounds.1

end Direct300.S3459
