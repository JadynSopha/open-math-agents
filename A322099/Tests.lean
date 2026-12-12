import Kernel
open Sun
-- Known size-eight witness and three negative checks.
example : testPath 1 8 id id [4,5,2,7,3,1,6,8] = true := by decide +kernel
example : cover 1 8 [4,5,2,7,3,1,6,6] = false := by decide +kernel
example : cover 1 8 [4,5,2,7,3,1,6,8,8] = false := by decide +kernel
example : testPath 1 8 id id [4,5,2,7,3,1,8,6] = false := by decide +kernel
example : penalty ≤ fee 5 5 := by decide +kernel
example : penalty ≤ fee 68 1 := by decide +kernel
