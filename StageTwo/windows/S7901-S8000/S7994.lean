import Direct300.Schedule

namespace Direct300.S7994

def slice : Slice := ⟨27580215897, 27583511064, 93068905884, 93080549836, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 205948 := by decide +kernel

def plan : Schedule 27580215897 27583511064 93068905884 93080549836 :=
  .leaf slice bounds.1

end Direct300.S7994
