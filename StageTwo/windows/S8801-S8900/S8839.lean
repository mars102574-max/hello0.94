import Direct300.Schedule

namespace Direct300.S8839

def slice : Slice := ⟨30358537910, 30361818894, 102908043132, 102919687081, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205062 := by decide +kernel

def plan : Schedule 30358537910 30361818894 102908043132 102919687081 :=
  .leaf slice bounds.1

end Direct300.S8839
