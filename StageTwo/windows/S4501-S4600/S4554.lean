import Direct300.Schedule

namespace Direct300.S4554

def slice : Slice := ⟨16118522071, 16121898924, 53013719929, 53025363877, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 211054 := by decide +kernel

def plan : Schedule 16118522071 16121898924 53013719929 53025363877 :=
  .leaf slice bounds.1

end Direct300.S4554
