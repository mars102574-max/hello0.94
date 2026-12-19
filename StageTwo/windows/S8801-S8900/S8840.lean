import Direct300.Schedule

namespace Direct300.S8840

def slice : Slice := ⟨30361818894, 30365099862, 102919687081, 102931331030, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205061 := by decide +kernel

def plan : Schedule 30361818894 30365099862 102919687081 102931331030 :=
  .leaf slice bounds.1

end Direct300.S8840
