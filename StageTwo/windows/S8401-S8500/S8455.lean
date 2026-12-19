import Direct300.Schedule

namespace Direct300.S8455

def slice : Slice := ⟨29097445698, 29100732936, 98436766560, 98448410508, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 205453 := by decide +kernel

def plan : Schedule 29097445698 29100732936 98436766560 98448410508 :=
  .leaf slice bounds.1

end Direct300.S8455
