import Direct300.Schedule

namespace Direct300.S9293

def slice : Slice := ⟨31846499088, 31849773047, 108194396163, 108206040112, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 204623 := by decide +kernel

def plan : Schedule 31846499088 31849773047 108194396163 108206040112 :=
  .leaf slice bounds.1

end Direct300.S9293
