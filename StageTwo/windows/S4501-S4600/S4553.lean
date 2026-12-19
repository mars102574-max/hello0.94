import Direct300.Schedule

namespace Direct300.S4553

def slice : Slice := ⟨16115145184, 16118522071, 53002075977, 53013719929, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 211056 := by decide +kernel

def plan : Schedule 16115145184 16118522071 53002075977 53013719929 :=
  .leaf slice bounds.1

end Direct300.S4553
